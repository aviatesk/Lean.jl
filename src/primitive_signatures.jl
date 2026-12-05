# Closed numeral reduction is part of Lean's kernel. For the operations using
# well-founded or fuel-based definitions, enable it only when the checked
# implementation and its transitive dependencies match the upstream prelude.
const signatures = TOML.parsefile(joinpath(@__DIR__, "primitive_signatures.toml"))
const primitive_operations = Dict(Tuple(entry["name"]) => entry["digest"]
                                 for entry in signatures["operations"])

const NamePart = Union{String,Int}
const NamePath = Tuple{Vararg{NamePart}}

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
        node.path = Tuple(path)
    end
    root
end
function primitivepath(e::ExportEnv,id)
    node = primitive_names
    while id != 1
        id,part = e.components[id]
        child = get(node.children,part,nothing)
        isnothing(child) && return nothing
        node = child
    end
    node.path
end
struct UnmatchedPrimitive <: Exception end

function qualified(e::ExportEnv,id)
    parts = NamePart[]
    while id != 1
        id,part = e.components[id]
        push!(parts,part)
    end
    return Tuple(reverse!(parts))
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
function groupnames(e::ExportEnv,kind,d)
    kind == "inductive" || return [name(e,d["name"])]
    Int32[name(e,item["name"]) for group in ("types","ctors","recs") for item in d[group]]
end

function fingerprint(e::ExportEnv,kind,data,group)
    localnames = Set(group)
    terms = Dict{Int32,String}()
    levels = Dict{Int32,String}()
    function globalref(id)
        id in localnames && return ("local",qualified(e,id))
        haskey(e.fingerprints,id) || throw(UnmatchedPrimitive())
        ("global",qualified(e,id),e.fingerprints[id])
    end
    function lev(id)::String
        get!(levels,id) do
            n = e.universes.nodes[id]
            n.tag == LZero && return "0"
            n.tag == LParam && return digest(("param",qualified(e,n.a)))
            n.tag == LSucc && return digest(("succ",lev(n.a)))
            a,b = lev(n.a),lev(n.b)
            n.tag == LMax && return digest(("max",minmax(a,b)))
            digest(("imax",a,b))
        end
    end
    function expr(id)::String
        get!(terms,id) do
            n = e.nodes[id]
            fields = if n.tag == Bound
                n.a
            elseif n.tag == SortTerm
                lev(n.a)
            elseif n.tag == ConstTerm
                (globalref(n.a),lev.(e.arguments[n.b]))
            elseif n.tag in (App,Pi,Lam)
                (expr(n.a),expr(n.b))
            elseif n.tag == LetTerm
                (expr(n.a),expr(n.b),expr(n.c))
            elseif n.tag == Proj
                (globalref(n.a),n.b,expr(n.c))
            elseif n.tag == Annot
                return expr(n.a)
            elseif n.tag == NatLit
                (globalref(first(e.nat)),e.literals[n.a])
            else
                throw(UnmatchedPrimitive())
            end
            digest((string(n.tag),fields))
        end
    end
    function normalized(k,x)
        if x isa AbstractDict
            return Tuple{String,Any}[(key,normalized(key,x[key])) for key in sort!(collect(keys(x)))]
        elseif x isa AbstractVector
            vals = Any[normalized(k,v) for v in x]
            if !isempty(x) && first(x) isa AbstractDict
                sort!(vals;by=fingerprintkey)
            end
            return vals
        elseif k in ("type","value","rhs") && x isa Integer
            return expr(term(e,x))
        elseif k in ("name","induct","ctor","levelParams","all","ctors") && x isa Integer
            return qualified(e,name(e,x))
        end
        x
    end
    digest((kind,normalized("",data)))
end

function matchprimitive!(e::ExportEnv,kind,d)
    owner = kind == "inductive" ? first(d["types"]) : d
    id = name(e,owner["name"])
    path = primitivepath(e,id)
    isnothing(path) && return
    members = groupnames(e,kind,d)
    signature = try
        fingerprint(e,kind,d,members)
    catch ex
        ex isa UnmatchedPrimitive || rethrow()
        return
    end
    for m in members
        e.fingerprints[m] = signature
    end
    if get(primitive_operations,path,nothing) == signature
        parent,label = e.components[id]
        if parent == get(e.parts,(Int32(1),"Int"),0)
            e.intnative[id] = Symbol(label)
            e.intctors = (e.parts[(parent,"ofNat")],e.parts[(parent,"negSucc")])
        else
            e.native[id] = Symbol(label)
        end
    end
end
