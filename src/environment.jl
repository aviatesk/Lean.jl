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

# A collision replaces the older closed value. The expression and
# substitution must both match before the cached entry can be used.
struct ClosedValues
    keys::Vector{UInt64}
    values::Vector{Union{Nothing,Value}}
    slots::Vector{Int}
end
function ClosedValues(n=32768)
    ispow2(n) || throw(ArgumentError("closed cache size must be a power of two"))
    ClosedValues(zeros(UInt64,n),fill(nothing,n),Int[])
end
@inline function closedslot(c,k)
    id,sub = k
    hash = UInt(id) ⊻ UInt(sub)*0x9e3779b97f4a7c15
    key = (UInt64(id) << 32) | UInt64(sub)
    key,1 + Int(hash & UInt(length(c.keys)-1))
end
@inline function Base.get(c::ClosedValues,k,default)
    key,i = closedslot(c,k)
    (@inbounds c.keys[i]) == key ? (@inbounds c.values[i]) : default
end
@inline function Base.setindex!(c::ClosedValues,v::Value,k)
    Base.@nospecialize v
    key,i = closedslot(c,k)
    iszero(@inbounds(c.keys[i])) && push!(c.slots,i)
    @inbounds c.keys[i] = key
    @inbounds c.values[i] = v
    c
end
Base.length(c::ClosedValues) = length(c.slots)
Base.isempty(c::ClosedValues) = isempty(c.slots)
function Base.empty!(c::ClosedValues)
    for i in c.slots
        @inbounds c.keys[i] = 0
        @inbounds c.values[i] = nothing
    end
    empty!(c.slots)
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

# Inferred types are cached against the identical semantic value. A
# collision evicts the previous entry.
struct ValueTypes
    keys::Vector{Union{Nothing,Value}}
    types::Vector{Union{Nothing,Value}}
    slots::Vector{Int}
end
ValueTypes(n=16384) = ValueTypes(fill(nothing,n),fill(nothing,n),Int[])
@inline valuetypeslot(c,v) = 1+Int(objectid(v) & UInt(length(c.keys)-1))
@inline function Base.get(c::ValueTypes,v::Value,default::Value)::Value
    Base.@nospecialize v default
    i = valuetypeslot(c,v)
    (@inbounds c.keys[i]) === v ? (@inbounds c.types[i])::Value : default
end
function Base.setindex!(c::ValueTypes,ty::Value,v::Value)
    Base.@nospecialize v ty
    i = valuetypeslot(c,v)
    isnothing(@inbounds c.keys[i]) && push!(c.slots,i)
    @inbounds c.keys[i] = v
    @inbounds c.types[i] = ty
    c
end
Base.length(c::ValueTypes) = length(c.slots)
function Base.empty!(c::ValueTypes)
    for i in c.slots
        @inbounds c.keys[i] = nothing
        @inbounds c.types[i] = nothing
    end
    empty!(c.slots)
    c
end

struct ProbeMiss
    a::Value
    b::Value
    depth::Int
    epoch::UInt64
    available::Int
    proofs::Bool
    parametersfirst::Bool
end
struct CongruenceMiss
    a::Value
    b::Value
    depth::Int
    epoch::UInt64
    mask::UInt64
    parametersfirst::Bool
    available::Int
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
    singlelevels::NameTable{Vector{Int32}} = NameTable{Vector{Int32}}()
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
    congruencemisses::Vector{Union{Nothing,CongruenceMiss}} = fill(nothing,2048)
    parametersfirst::Bool = false
    forwardcongruence::Bool = false
    retryconversion::Bool = false
    switchfuel::Int = 0
    quot::Dict{String,Int32} = Dict()
    native::NameTable{Symbol} = NameTable{Symbol}()
    intnative::NameTable{Symbol} = NameTable{Symbol}()
    listrules::NameTable{Union{ListRule,ZipRule,IndexRule}} = NameTable{Union{ListRule,ZipRule,IndexRule}}()
    intctors::NTuple{2,Int32} = (0,0)
    bools::NTuple{3,Int32} = (0,0,0)
    stringops::Vector{Int32} = Int32[]
    families::NameTable{Tuple{Int,Int,Vector{Int32}}} = NameTable{Tuple{Int,Int,Vector{Int32}}}()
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
    # Values whose equivalence links must be cleared together.
    equalvalues::Vector{Value} = Value[]
    valuedomains::Union{Nothing,ValueTypes} = nothing
    proofheads::BitSet = BitSet()
    proofargs::Vector{UInt64} = UInt64[0]
    predicates::Dict{Int32,Int} = Dict()
    typewrappers::BitSet = BitSet()
end
