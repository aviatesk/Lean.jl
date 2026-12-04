@enum TermTag::UInt8 Bound SortTerm ConstTerm App Lam Pi LetTerm Proj NatLit StrLit Annot
struct Node
    tag::TermTag
    a::Int32
    b::Int32
    c::Int32
end
Node(tag, a, b=0) = Node(tag, a, b, 0)

# Keep the facts used together during checking in one 16-byte record.
struct ExprFacts
    mask::UInt64
    support::Int32
    uses::UInt8
    appdepth::UInt8
    leveldependent::Bool
end

struct FieldProjection
    count::Int32
    argument::Int32
    family::Int32
    field::Int32
end
struct IndexRule
    nil::Int32
    cons::Int32
end
struct ListRule
    op::Symbol
    arity::Int
    nil::Int32
    cons::Int32
end
struct ZipRule
    nil::Int32
    cons::Int32
    none::Int32
    some::Int32
    cases::UInt8
end
struct BranchCall
    head::Node
    args::Vector{Int32}
    arity::Int
    argument::Int
    operands::Union{Nothing,Vector{Int32}}
end
struct CaseBranch
    argument::Int
    parameters::Int
    fields::Int
    operands::Union{Nothing,Vector{Int32}}
    call::Union{Nothing,BranchCall}
end
CaseBranch(a,p,f,ops) = CaseBranch(a,p,f,ops,nothing)
CaseBranch(arg,parameters,fields) = CaseBranch(arg,parameters,fields,nothing)
struct CaseAnalysis
    count::Int
    major::Int
    branches::Dict{Int32,CaseBranch}
    projection::Union{Nothing,FieldProjection}
end
CaseAnalysis(count,major,branches) = CaseAnalysis(count,major,branches,nothing)
struct Declaration
    params::Vector{Int32}
    ty::Int32
    body::Int32  # zero for opaque constants
    height::Int
    projection::Union{Nothing,FieldProjection}
    cases::Union{Nothing,CaseAnalysis}
    unusedargs::UInt64
    lambdas::UInt8
end
Declaration(p,t,b,h,projection,cases) = Declaration(p,t,b,h,projection,cases,0,0)
Declaration(p,t,b,h) = Declaration(p,t,b,h,nothing,nothing)
Declaration(p,t,b) = Declaration(p,t,b,0)
struct ComputationRule
    nfields::Int
    rhs::Int32
    ctorparams::Int
    minor::Int
    # Each recursive call uses this field as major premise at the same
    # parameters and motive. More general calls use the verified RHS.
    recursivefields::Union{Nothing,Vector{Int}}
end
struct RecInfo
    nparams::Int
    nmotives::Int
    nindices::Int
    nminors::Int
    k::Bool
    rules::Dict{Int32,ComputationRule}
end
struct StructInfo
    ctor::Int32
    nparams::Int
    nfields::Int
    indexed::Bool
    recursive::Bool
end
# Kernel name IDs are dense even when the external export uses sparse IDs.
# A direct lookup avoids hashing on each delta, projection and recursor step.
struct NameTable{T}
    slots::Vector{Union{Nothing,T}}
end
NameTable{T}() where T = NameTable{T}(Union{Nothing,T}[])
@inline function Base.get(t::NameTable,id,default)
    1 <= id <= length(t.slots) || return default
    value = @inbounds t.slots[id]
    isnothing(value) ? default : value
end
Base.haskey(t::NameTable,id) = !isnothing(get(t,id,nothing))
@inline function Base.getindex(t::NameTable{T},id) where T
    value = get(t,id,nothing)
    isnothing(value) && throw(KeyError(id))
    value::T
end
function Base.setindex!(t::NameTable{T},value::T,id) where T
    if id > length(t.slots)
        n = length(t.slots)
        resize!(t.slots,max(id,2n,16))
        fill!(@view(t.slots[n+1:end]),nothing)
    end
    t.slots[id] = value
end

# Exports normally allocate sequential IDs. Preserve direct indexing until
# the first gap, then map subsequent IDs into the same compact node arrays.
mutable struct ExportIDs
    firstgap::Int32
    sparse::Dict{Int32,Int32}
end
ExportIDs() = ExportIDs(typemax(Int32),Dict{Int32,Int32}())

# All semantic values use the same dictionary insertion method.
struct ValueEntry
    value::Value
end
mutable struct LocalCache
    id::Int32
    value::Value
    rest::Union{Nothing,Dict{Int32,ValueEntry}}
end

mutable struct UniverseSubstitution
    params::Vector{Int32}
    levels::Vector{Int32}
    id::Int32
end

mutable struct ScopeCaches
    sub::UniverseSubstitution
    evaluated::Union{Nothing,LocalCache}
    checked::Union{Nothing,LocalCache}
    delayed::Union{Nothing,LocalCache}
end

mutable struct Binding
    val::Value
    ty::Value
    link::Binding
    depth::Int
    caches::Union{Nothing,ScopeCaches}
    function Binding(val,ty,parent,depth)
        if isnothing(parent)
            root = new(val,ty)
            root.link = root
            root.depth = depth
            root.caches = nothing
            return root
        end
        new(val,ty,parent,depth,nothing)
    end
end
# Roots use a self-link so lookup can follow a concrete Binding field.
# Only lookup traverses raw links, after checking the requested depth.
outerbinding(ctx::Binding) = ctx.depth == 1 ? nothing : ctx.link

# Internal expression and substitution IDs are positive. A zero key marks
# an empty slot. Colliding pairs stay in the overflow table until reset.
struct ClosedValues
    keys::Vector{UInt64}
    values::Vector{Union{Nothing,Value}}
    slots::Vector{Int}
    overflow::Dict{UInt64,ValueEntry}
end
function ClosedValues(n=8192)
    ispow2(n) || throw(ArgumentError("closed cache size must be a power of two"))
    ClosedValues(zeros(UInt64,n),fill(nothing,n),Int[],Dict{UInt64,ValueEntry}())
end
@inline function closedslot(c,k)
    id,sub = k
    hash = UInt(id) ⊻ UInt(sub)*0x9e3779b97f4a7c15
    key = (UInt64(id) << 32) | UInt64(sub)
    key,1 + Int(hash & UInt(length(c.keys)-1))
end
@inline function Base.get(c::ClosedValues,k,default)
    key,i = closedslot(c,k)
    prior = @inbounds c.keys[i]
    prior == key && return @inbounds c.values[i]
    iszero(prior) && return default
    hit = get(c.overflow,key,nothing)
    isnothing(hit) ? default : hit.value
end
@inline function Base.setindex!(c::ClosedValues,v::Value,k)
    Base.@nospecialize v
    key,i = closedslot(c,k)
    prior = @inbounds c.keys[i]
    if iszero(prior) || prior == key
        iszero(prior) && push!(c.slots,i)
        @inbounds c.keys[i] = key
        @inbounds c.values[i] = v
    else
        c.overflow[key] = ValueEntry(v)
    end
    c
end
Base.length(c::ClosedValues) = length(c.slots)+length(c.overflow)
Base.isempty(c::ClosedValues) = isempty(c.slots) && isempty(c.overflow)
function Base.empty!(c::ClosedValues)
    for i in c.slots
        @inbounds c.keys[i] = 0
        @inbounds c.values[i] = nothing
    end
    empty!(c.slots)
    empty!(c.overflow)
    c
end

struct CaptureCache
    keys::Vector{UInt64}
    bindings::Vector{Union{Nothing,Binding}}
    results::Vector{Union{Nothing,Value}}
    slots::Vector{Int}
end
CaptureCache(n=8192) = CaptureCache(zeros(UInt64,n),fill(nothing,n),fill(nothing,n),Int[])
function clearcaptures!(cache)
    for i in cache.slots
        cache.keys[i] = 0
        cache.bindings[i] = nothing
        cache.results[i] = nothing
    end
    empty!(cache.slots)
end

# A collision forgets a proven equality. Only the identical semantic value
# can follow a stored parent during conversion.
struct ValueParents
    keys::Vector{Union{Nothing,Value}}
    parents::Vector{Union{Nothing,Value}}
    slots::Vector{Int}
end
ValueParents(n=16384) = ValueParents(fill(nothing,n),fill(nothing,n),Int[])
@inline parentslot(c,v) = 1+Int(objectid(v) & UInt(length(c.keys)-1))
@inline function Base.get(c::ValueParents,v::Value,default::Value)::Value
    Base.@nospecialize v default
    i = parentslot(c,v)
    (@inbounds c.keys[i]) === v ? (@inbounds c.parents[i])::Value : default
end
function Base.setindex!(c::ValueParents,parent::Value,v::Value)
    Base.@nospecialize v parent
    i = parentslot(c,v)
    isnothing(@inbounds c.keys[i]) && push!(c.slots,i)
    @inbounds c.keys[i] = v
    @inbounds c.parents[i] = parent
    c
end
Base.length(c::ValueParents) = length(c.slots)
function Base.empty!(c::ValueParents)
    for i in c.slots
        @inbounds c.keys[i] = nothing
        @inbounds c.parents[i] = nothing
    end
    empty!(c.slots)
    c
end

struct ProbeMiss
    a::Value
    b::Value
    depth::Int
    epoch::UInt64
    proofs::Bool
end
abstract type PendingCheck end

Base.@kwdef mutable struct ExportEnv
    nameids::ExportIDs = ExportIDs()
    levelids::ExportIDs = ExportIDs()
    termids::ExportIDs = ExportIDs()
    facts::Vector{ExprFacts} = ExprFacts[]
    nodes::Vector{Node} = Node[]
    names::Vector{Int32} = Int32[1]
    parts::Dict{Tuple{Int32,Union{Int,String}},Int32} = Dict()
    components::Vector{Tuple{Int32,Union{Int,String}}} = [(Int32(0),"")]
    fingerprints::Dict{Int32,String} = Dict()
    levels::Vector{Int32} = [ZERO]
    universes::Universes = Universes()
    arguments::Vector{Vector{Int32}} = [Int32[]]
    levelbuf::Vector{Int32} = Int32[]
    argids::Dict{Vector{Int32},Int32} = Dict(Int32[] => Int32(1))
    literals::Vector{String} = String[]
    numbers::Dict{Int32,Union{UInt64,BigInt}} = Dict()
    declarations::NameTable{Declaration} = NameTable{Declaration}()
    datactors::Dict{Int32,Tuple{Int,Int}} = Dict()
    recursors::NameTable{RecInfo} = NameTable{RecInfo}()
    structures::NameTable{StructInfo} = NameTable{StructInfo}()
    nat::NTuple{3,Int32} = (0,0,0)
    fuel::Int = 0
    betas::Int = 0
    previousnodes::Int = 0
    convdepth::Int = 0
    convlimit::Int = 1200
    binderdepth::Int = 0
    pendingchecks::Union{Nothing,Vector{PendingCheck}} = nothing
    whnfdepth::Int = 0
    speculative::Bool = false
    probeparametersfirst::Bool = false
    probelimit::Int = 1500
    probeepoch::UInt64 = 0
    probemisses::Vector{Union{Nothing,ProbeMiss}} = fill(nothing,2048)
    parametersfirst::Bool = false
    forwardcongruence::Bool = false
    switchfuel::Int = 0
    quot::Dict{String,Int32} = Dict()
    native::NameTable{Symbol} = NameTable{Symbol}()
    intnative::NameTable{Symbol} = NameTable{Symbol}()
    listrules::NameTable{Union{ListRule,ZipRule,IndexRule}} = NameTable{Union{ListRule,ZipRule,IndexRule}}()
    intctors::NTuple{2,Int32} = (0,0)
    bools::NTuple{3,Int32} = (0,0,0)
    stringops::Vector{Int32} = Int32[]
    families::Dict{Int32,Tuple{Int,Int,Vector{Int32}}} = Dict()
    substitutions::Dict{Tuple{Vector{Int32},Vector{Int32}},Int32} = Dict()
    evaluations::ClosedValues = ClosedValues()
    checkedtypes::ClosedValues = ClosedValues()
    delayed::ClosedValues = ClosedValues()
    applications::Vector{Union{Nothing,Value}} = fill(nothing,32768)
    appslots::Vector{Int} = Int[]
    apphashes::Vector{UInt8} = zeros(UInt8,length(applications))
    openvalues::CaptureCache = CaptureCache()
    openthunks::CaptureCache = CaptureCache()
    opentypes::CaptureCache = CaptureCache()
    freshbindings::Vector{Union{Nothing,Binding}} = fill(nothing,8192)
    freshslots::Vector{Int} = Int[]
    equalvalues::ValueParents = ValueParents()
    valuedomains::Union{Nothing,ValueParents} = nothing
    proofheads::BitSet = BitSet()
    proofargs::Vector{UInt64} = UInt64[0]
    predicates::Dict{Int32,Int} = Dict()
    typewrappers::BitSet = BitSet()
end

function nat(x)::Int32
    x isa Integer && !(x isa Bool) && 0 <= x < typemax(Int32) || reject("invalid index")
    Int32(x)
end
function ref(table, ids, x)::Int32
    key = nat(x)
    if key >= ids.firstgap
        i = get(ids.sparse,key,Int32(0))
        i != 0 || reject("unknown export ID $key")
        return i
    end
    i = key + Int32(1)
    i <= length(table) || reject("out-of-range reference $key")
    i
end
name(e, x) = e.names[ref(e.names,e.nameids,x)]
level(e, x) = e.levels[ref(e.levels,e.levelids,x)]
term(e, x) = ref(e.nodes,e.termids,x)
names(e, xs) = Int32[name(e, x) for x in xs]

function appendid!(items, ids, raw, value)
    key = nat(raw)
    if ids.firstgap != typemax(Int32) || key != length(items)
        if ids.firstgap == typemax(Int32)
            ids.firstgap = Int32(length(items))
        end
        key >= ids.firstgap && !haskey(ids.sparse,key) || reject("duplicate export ID $key")
        ids.sparse[key] = Int32(length(items)+1)
    end
    push!(items,value)
end
# After crossing a binder, index 64 becomes index 63. The depth records
# whether that untracked bit could be present.
underbinder(body::ExprFacts) = (body.mask >> 1) | (UInt64(body.support > 64) << 63)

function addnode!(e,id,n)
    if n.tag == App
        # A bound operand also carries its one-based context index in c.
        operand = e.nodes[n.b]
        n = Node(App,n.a,n.b,operand.tag == Bound ? operand.a+Int32(1) : Int32(0))
    end
    appendid!(e.nodes,e.termids,id,n)
    appdepth = 0
    depth = Int32(0)
    bits = UInt64(0)
    dependent = false
    if n.tag == App
        fn, arg = use!(e,n.a), use!(e,n.b)
        appdepth = min(255,1 + max(fn.appdepth,arg.appdepth))
        depth = max(fn.support,arg.support)
        bits = fn.mask | arg.mask
        dependent = fn.leveldependent | arg.leveldependent
    elseif n.tag in (Lam,Pi)
        domain, body = use!(e,n.a), use!(e,n.b)
        depth = max(domain.support,body.support-Int32(1))
        bits = domain.mask | underbinder(body)
        dependent = domain.leveldependent | body.leveldependent
    elseif n.tag == LetTerm
        ty, value, body = use!(e,n.a), use!(e,n.b), use!(e,n.c)
        depth = max(ty.support,value.support,body.support-Int32(1))
        bits = ty.mask | value.mask | underbinder(body)
        dependent = ty.leveldependent | value.leveldependent | body.leveldependent
    elseif n.tag in (Proj,Annot)
        child = use!(e,n.tag == Proj ? n.c : n.a)
        depth, bits, dependent = child.support, child.mask, child.leveldependent
    elseif n.tag == Bound
        depth = n.a+Int32(1)
        bits = UInt64(1) << n.a
    elseif n.tag == ConstTerm
        dependent = any(i->e.universes.hasparams[i],e.arguments[n.b])
    elseif n.tag == SortTerm
        dependent = e.universes.hasparams[n.a]
    end
    push!(e.facts,ExprFacts(bits,depth,0,appdepth,dependent))
end
function use!(e,i)
    f = e.facts[i]
    if f.uses < 2
        e.facts[i] = ExprFacts(f.mask,f.support,f.uses+0x01,f.appdepth,f.leveldependent)
    end
    f
end
function decodeexpr(e, r)
    if haskey(r, "app")
        d = r["app"]
        Node(App, term(e, d["fn"]), term(e, d["arg"]))
    elseif haskey(r, "const")
        d = r["const"]
        us = Int32[level(e,x) for x in d["us"]]
        i = get!(e.argids, us) do
            push!(e.arguments, us)
            Int32(length(e.arguments))
        end
        Node(ConstTerm, name(e, d["name"]), i)
    elseif haskey(r, "forallE") || haskey(r, "lam")
        pi = haskey(r, "forallE")
        d = r[pi ? "forallE" : "lam"]
        name(e, d["name"])
        Node(pi ? Pi : Lam, term(e, d["type"]), term(e, d["body"]))
    elseif haskey(r, "bvar")
        Node(Bound, nat(r["bvar"]))
    elseif haskey(r, "sort")
        Node(SortTerm, level(e, r["sort"]))
    elseif haskey(r, "letE")
        d = r["letE"]
        name(e, d["name"])
        Node(LetTerm, term(e,d["type"]), term(e,d["value"]), term(e,d["body"]))
    elseif haskey(r, "proj")
        d = r["proj"]
        Node(Proj, name(e,d["typeName"]), nat(d["idx"]), term(e,d["struct"]))
    elseif haskey(r, "natVal") || haskey(r, "strVal")
        num = haskey(r, "natVal")
        push!(e.literals, r[num ? "natVal" : "strVal"])
        Node(num ? NatLit : StrLit, length(e.literals))
    elseif haskey(r, "mdata")
        Node(Annot, term(e,r["mdata"]["expr"]))
    else
        decline("unknown expression")
    end
end
function addname!(e,raw,parent,part)
    key = (name(e,parent),part)
    id = get!(e.parts,key,Int32(length(e.names)+1))
    appendid!(e.names,e.nameids,raw,id)
    push!(e.components,key)
    push!(e.proofargs,0)
end
function record!(f, e, r)
    if haskey(r, "ie")
        addnode!(e,r["ie"],decodeexpr(e,r))
    elseif haskey(r, "in")
        numeric = haskey(r, "num")
        d = r[numeric ? "num" : "str"]
        part = numeric ? d["i"]::Int : d["str"]::String
        numeric && part < 0 && reject("negative name component")
        addname!(e,r["in"],d["pre"],part)
    elseif haskey(r, "il")
        u = if haskey(r, "succ")
            universe!(e.universes, LSucc, level(e,r["succ"]))
        elseif haskey(r, "param")
            universe!(e.universes, LParam, name(e,r["param"]))
        else
            mx = haskey(r, "max")
            a, b = r[mx ? "max" : "imax"]
            universe!(e.universes, mx ? LMax : LIMax, level(e,a), level(e,b))
        end
        appendid!(e.levels,e.levelids,r["il"],u)
    else
        length(r) == 1 || reject("ambiguous declaration")
        kind = first(keys(r))
        f(e, kind, r[kind])
    end
end

# Let libc dispatch the newline search to its CPU-specific SIMD implementation.
@inline function findnewline(chunk,start)
    GC.@preserve chunk begin
        ptr = pointer(chunk,start)
        found = ccall(:memchr,Ptr{UInt8},(Ptr{UInt8},Cint,Csize_t),
                      ptr,10,sizeof(chunk)-start+1)
        found == C_NULL ? 0 : start + Int(found-ptr)
    end
end
# A record can cross any number of blocks, including inside a UTF-8 codepoint.
function eachrecord(f, io, newline::F=findnewline) where F
    carry = IOBuffer()
    while !eof(io)
        chunk = if io isa IOStream
            # String takes ownership of this buffer after readbytes! fills it.
            buf = Base.StringVector(1 << 20)
            n = readbytes!(io,buf)
            String(resize!(buf,n))
        else
            String(read(io,1 << 20))
        end
        start = 1
        while start <= sizeof(chunk)
            stop = newline(chunk,start)
            if stop == 0
                write(carry, @view codeunits(chunk)[start:end])
                break
            elseif position(carry) > 0
                write(carry, @view codeunits(chunk)[start:stop-1])
                f(String(take!(carry)))
            else
                f(SubString(chunk,start,prevind(chunk,stop)))
            end
            start = stop+1
        end
    end
    position(carry) > 0 && f(String(take!(carry)))
    nothing
end

function readexport(f, io::IO, newline::F=findnewline) where F
    size = if io isa IOStream
        info = stat(io)
        isfile(info) ? info.size - position(io) : 0
    elseif io isa IOBuffer
        bytesavailable(io)
    else
        0
    end
    large = size > 1 << 30
    e = large ? ExportEnv(
        applications=fill(nothing,131072),
        equalvalues=ValueParents(131072),
        valuedomains=ValueParents(65536),
        openvalues=CaptureCache(32768),
        openthunks=CaptureCache(32768),
        opentypes=CaptureCache(32768),
    ) : ExportEnv()
    eof(io) && reject("empty export")
    line = Ref(1)
    try
        meta = JSON.parse(readline(io))["meta"]
        meta["format"]["version"] == "3.1.0" || decline("unsupported export version")
        # Large file imports benefit from reserving the parallel expression
        # arrays up front. Bound the reservation even for sparse input.
        cap = large && io isa IOStream ? 1 << 27 : 1 << 23
        hint = clamp(size ÷ 56,0,cap)
        for array in (e.nodes,e.facts)
            sizehint!(array,hint)
        end
        eachrecord(io,newline) do s
            line[] += 1
            fastrecord!(e, s) || record!(f, e, JSON.parse(s))
        end
    catch err
        err isa Verdict && throw(Verdict(err.code, "line $(line[]): $(err.message)"))
        err isa Union{KeyError,ArgumentError,TypeError,InexactError,BoundsError} &&
            reject("line $(line[]): malformed export ($(sprint(showerror,err)))")
        rethrow()
    end
    e
end

include("fastrecords.jl")
