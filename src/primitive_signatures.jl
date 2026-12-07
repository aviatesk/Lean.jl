# Closed numeral reduction is part of Lean's kernel. For the operations using
# well-founded or fuel-based definitions, enable it only when the checked
# implementation and its transitive dependencies match the upstream prelude.
const signatures = TOML.parsefile(joinpath(@__DIR__, "primitive_signatures.toml"))
const NamePart = Union{String,Int}
const NamePath = Vector{NamePart}
const primitive_operations = let table = Dict{NamePath,Vector{String}}()
    for entry in signatures["operations"]
        push!(get!(Vector{String}, table, NamePart[entry["name"]...]), entry["digest"])
    end
    table
end

mutable struct PrimitiveNames
    children::Dict{NamePart,PrimitiveNames}
    path::Union{Nothing,NamePath}
end
PrimitiveNames() = PrimitiveNames(Dict{NamePart,PrimitiveNames}(), nothing)

# Export names already link to their parents. Walk from the final component
# to the root and reuse the stored path on an exact match.
const primitive_names = let root = PrimitiveNames()
    for path in signatures["groups"]
        node = root
        for part in Iterators.reverse(path)
            node = get!(PrimitiveNames, node.children, part)
        end
        node.path = NamePart[path...]
    end
    root
end
# Final components of the primitive names, bucketed by byte length.
const primitive_leaves = let leaves = [k for k in keys(primitive_names.children) if k isa String]
    buckets = [String[] for _ = 0:maximum(sizeof, leaves)]
    foreach(leaf -> push!(buckets[sizeof(leaf)+1], leaf), leaves)
    buckets
end
@inline function textequals(p::NamePool, offset::Int, text::String)::Bool
    GC.@preserve p text 0 == ccall(:memcmp, Cint, (Ptr{UInt8}, Ptr{UInt8}, Csize_t),
        pointer(p.bytes, offset + 1), pointer(text), sizeof(text))
end
# The root's child for the final component of name `id`. Most declarations
# fail here without the cost of materializing their components.
function primitiveroot(p::NamePool, id::Integer)::Union{Nothing,PrimitiveNames}
    label = p.labels[id]
    label < 0 && return get(primitive_names.children, -(label + 1), nothing)
    len = p.lengths[id]
    len >= length(primitive_leaves) && return nothing
    for leaf in primitive_leaves[len+1]
        textequals(p, label, leaf) && return primitive_names.children[leaf]
    end
    nothing
end
# The child of `node` labeled like component `id`, compared without building strings.
function primitivechild(node::PrimitiveNames, p::NamePool, id::Integer)::Union{Nothing,PrimitiveNames}
    label = p.labels[id]
    for (key, child) in node.children
        if label < 0
            key isa Int && key == -(label + 1) && return child
        else
            key isa String && sizeof(key) == p.lengths[id] && textequals(p, label, key) && return child
        end
    end
    nothing
end
function primitivepath(e::ExportEnv, id)
    id == 1 && return nothing
    p = e.parts
    node = primitiveroot(p, id)
    id = p.parents[id]
    while node !== nothing && id != 1
        node = primitivechild(node, p, id)
        id = p.parents[id]
    end
    node === nothing ? nothing : node.path
end
struct UnmatchedPrimitive <: Exception end

function qualified(e::ExportEnv, id)
    parts = NamePart[]
    while id != 1
        id, part = e.parts[id]
        push!(parts, part)
    end
    return reverse!(parts)
end

# Tag values and delimit variable-length fields so fingerprints do not depend
# on the textual representation of an export or the ordering of its objects.
function writefingerprint(io, x::AbstractString)
    print(io, 's', ncodeunits(x), ':', x)
end
writefingerprint(io, x::Integer) = print(io, 'i', x, ';')
writefingerprint(io, x::Float64) = print(io, 'f', bitstring(x))
writefingerprint(io, x::Bool) = print(io, x ? 't' : 'f', ';')
writefingerprint(io, ::Nothing) = print(io, 'n')
function writefingerprint(io, values::Union{Tuple,AbstractVector})
    print(io, '[', length(values), ':')
    for value in values
        writefingerprint(io, value)
    end
end

fingerprintkey(x) = sprint(writefingerprint, x)
digest(x) = bytes2hex(sha256(fingerprintkey(x)))
function groupnames(e::ExportEnv, kind, d)
    kind == "inductive" || return [name(e, d["name"])]
    Int32[name(e, item["name"]) for group in ("types", "ctors", "recs") for item in d[group]]
end
groupnames(e::ExportEnv, ::AbstractString, d::ConstantFields) = [name(e, d.name)]

# The generic hint of a definition with unfolding height `height`.
hintvalue(height::Int) =
    height == typemax(Int) ? "abbrev" : height == 0 ? "opaque" :
    Dict{String,Any}("regular" => height - 1)

# Materialize only for fingerprinting, which canonicalizes the original IDs.
function constantmetadata(kind::AbstractString, d::ConstantFields)
    fields = Dict{String,Any}("all" => Any[Int(d.allid)],
        "levelParams" => Any[Int(d.params[i]) for i = 1:d.nparams],
        "name" => Int(d.name), "type" => Int(d.type), "value" => Int(d.value))
    kind == "def" && merge!(fields, Dict{String,Any}("hints" => hintvalue(d.hint), "safety" => "safe"))
    kind == "opaque" && (fields["isUnsafe"] = false)
    fields
end

struct FingerprintContext
    env::ExportEnv
    localnames::Set{Int32}
    terms::Dict{Int32,String}
    levels::Dict{Int32,String}
end

function globalref(c::FingerprintContext, id)
    id in c.localnames && return ("local", qualified(c.env, id))
    haskey(c.env.fingerprints, id) || throw(UnmatchedPrimitive())
    ("global", qualified(c.env, id), c.env.fingerprints[id])
end

function fingerprintlevel(c::FingerprintContext, id)::String
    get!(c.levels, id) do
        n = c.env.universes.nodes[id]
        n.tag == LZero && return "0"
        n.tag == LParam && return digest(("param", qualified(c.env, n.a)))
        n.tag == LSucc && return digest(("succ", fingerprintlevel(c, n.a)))
        a, b = fingerprintlevel(c, n.a), fingerprintlevel(c, n.b)
        n.tag == LMax && return digest(("max", minmax(a, b)))
        digest(("imax", a, b))
    end
end

function fingerprintexprfields(c::FingerprintContext, n)
    e = c.env
    n.tag == Bound && return n.a
    n.tag == SortTerm && return fingerprintlevel(c, n.a)
    n.tag == ConstTerm && return (globalref(c, n.a), map(id -> fingerprintlevel(c, id), e.arguments[n.b]))
    n.tag in (App, Pi, Lam) && return (fingerprintexpr(c, n.a), fingerprintexpr(c, n.b))
    n.tag == LetTerm && return (fingerprintexpr(c, n.a), fingerprintexpr(c, n.b), fingerprintexpr(c, n.c))
    n.tag == Proj && return (globalref(c, n.a), n.b, fingerprintexpr(c, n.c))
    n.tag == NatLit && return (globalref(c, first(e.nat)), e.literals[n.a])
    throw(UnmatchedPrimitive())
end

function fingerprintexpr(c::FingerprintContext, id)::String
    get!(c.terms, id) do
        n = c.env.nodes[id]
        n.tag == Annot && return fingerprintexpr(c, n.a)
        digest((string(n.tag), fingerprintexprfields(c, n)))
    end
end

function fingerprintnormalized(c::FingerprintContext, k, x)
    if x isa AbstractDict
        return Tuple{String,Any}[(key, fingerprintnormalized(c, key, x[key])) for key in sort!(collect(keys(x)))]
    elseif x isa AbstractVector
        vals = Any[fingerprintnormalized(c, k, v) for v in x]
        if !isempty(x) && first(x) isa AbstractDict
            sort!(vals; by = fingerprintkey)
        end
        return vals
    elseif k in ("type", "value", "rhs") && x isa Integer
        return fingerprintexpr(c, term(c.env, x))
    elseif k in ("name", "induct", "ctor", "levelParams", "all", "ctors") && x isa Integer
        return qualified(c.env, name(c.env, x))
    end
    x
end

function fingerprint(e::ExportEnv, kind, data, group)
    c = FingerprintContext(e, Set(group), Dict{Int32,String}(), Dict{Int32,String}())
    digest((kind, fingerprintnormalized(c, "", data)))
end
fingerprint(e::ExportEnv, kind, data::ConstantFields, group) =
    fingerprint(e, kind, constantmetadata(kind, data), group)

function enableprimitive!(e::ExportEnv, id)
    parent, label = e.parts[id]
    if parent == get(e.parts, (Int32(1), "Int"), 0)
        e.intnative[id] = Symbol(label)
        e.intctors = (e.parts[(parent, "ofNat")], e.parts[(parent, "negSucc")])
    else
        e.native[id] = Symbol(label)
    end
end

function matchprimitive!(e::ExportEnv, kind, d)
    id = kind == "inductive" ? name(e, first(d["types"])["name"]) : name(e, declname(d))
    matchprimitive!(e, kind, d, id)
end
matchprimitive!(e::ExportEnv, kind::AbstractString, d::ConstantFields) =
    matchprimitive!(e, kind, d, name(e, d.name))
function matchprimitive!(e::ExportEnv, kind, d, id)
    path = primitivepath(e, id)
    isnothing(path) && return
    members = groupnames(e, kind, d)
    signature = try
        fingerprint(e, kind, d, members)
    catch ex
        ex isa UnmatchedPrimitive || rethrow()
        return
    end
    for m in members
        e.fingerprints[m] = signature
    end
    accepted = get(primitive_operations, path, nothing)
    isnothing(accepted) && return
    signature in accepted && enableprimitive!(e, id)
end
