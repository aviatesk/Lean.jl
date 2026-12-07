@enum TermTag::UInt8 Bound SortTerm ConstTerm App Lam Pi LetTerm Proj NatLit StrLit Annot
# `flags` caches the facts the evaluator reads on every visit; see `nodeflags`.
struct Node
    tag::TermTag
    flags::UInt8
    a::Int32
    b::Int32
    c::Int32
end
Node(tag, a, b = 0) = Node(tag, a, b, 0)
Node(tag, a, b, c) = Node(tag, 0x00, a, b, c)

# Keep the facts used together during checking in one 16-byte record.
# Bit i of `mask` records whether de Bruijn index i occurs; `support` is one
# more than the largest index that occurs, so zero means closed.
struct ExprFacts
    mask::UInt64
    support::Int32
    leveldependent::Bool
end
# Node flags: closed, depends on universe parameters, reads de Bruijn index 0.
const CLOSED = 0x01
const LEVELDEP = 0x02
const READSZERO = 0x04
# The top five bits store the application spine length, saturated at 31.
const SPINE_LIMIT = 0x1f
@inline shortspinelength(n::Node) = n.flags >> 3
nodeflags(f::ExprFacts) =
    (f.support == 0 ? CLOSED : 0x00) | (f.leveldependent ? LEVELDEP : 0x00) |
    (isodd(f.mask) ? READSZERO : 0x00)
withflags(n::Node, f::ExprFacts) = Node(n.tag, n.flags | nodeflags(f), n.a, n.b, n.c)
@inline isclosed(n::Node) = !iszero(n.flags & CLOSED)
@inline leveldependent(n::Node) = !iszero(n.flags & LEVELDEP)
@inline readszero(n::Node) = !iszero(n.flags & READSZERO)

# `height` orders lazy delta unfolding: zero for opaque hints, the regular
# height plus one, or typemax for abbreviations. `body` is zero when the
# constant does not unfold.
struct Declaration
    paramsid::Int32
    ty::Int32
    body::Int32
    height::Int
end
Declaration(p, t, b) = Declaration(p, t, b, 0)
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
    # A proposition that eliminates into every sort, so all its fields are proofs.
    proofeta::Bool
end
# Kernel name IDs are dense even when the external export uses sparse IDs.
# A direct lookup avoids hashing on each delta, projection and recursor step.
struct NameTable{T}
    slots::Vector{Union{Nothing,T}}
end
NameTable{T}() where {T} = NameTable{T}(Union{Nothing,T}[])
@inline function Base.get(t::NameTable, id, default)
    1 <= id <= length(t.slots) || return default
    value = @inbounds t.slots[id]
    isnothing(value) ? default : value
end
Base.haskey(t::NameTable, id) = !isnothing(get(t, id, nothing))
@inline function Base.getindex(t::NameTable{T}, id) where {T}
    value = get(t, id, nothing)
    isnothing(value) && throw(KeyError(id))
    value::T
end
function Base.setindex!(t::NameTable{T}, value::T, id) where {T}
    if id > length(t.slots)
        n = length(t.slots)
        resize!(t.slots, max(id, 2n, 16))
        fill!(@view(t.slots[n+1:end]), nothing)
    end
    t.slots[id] = value
end

# Keep the direct index untraced for sparse tables with pointer-bearing entries.
struct PooledTable{T}
    positions::Vector{Int32}
    items::Vector{T}
end
PooledTable{T}() where {T} = PooledTable{T}(Int32[], T[])
@inline function Base.get(t::PooledTable, id, default)
    1 <= id <= length(t.positions) || return default
    i = @inbounds t.positions[id]
    iszero(i) ? default : @inbounds t.items[i]
end
Base.haskey(t::PooledTable, id) = 1 <= id <= length(t.positions) && !iszero(@inbounds t.positions[id])
@inline function Base.getindex(t::PooledTable, id)
    haskey(t, id) || throw(KeyError(id))
    @inbounds t.items[t.positions[id]]
end
function Base.setindex!(t::PooledTable{T}, value::T, id) where {T}
    if id > length(t.positions)
        n = length(t.positions)
        resize!(t.positions, max(id, 2n, 16))
        fill!(@view(t.positions[n+1:end]), Int32(0))
    end
    i = t.positions[id]
    if iszero(i)
        push!(t.items, value)
        t.positions[id] = Int32(length(t.items))
    else
        t.items[i] = value
    end
    value
end

# Exports normally allocate sequential IDs. Preserve direct indexing until
# the first gap, then map subsequent IDs into the same compact node arrays.
mutable struct ExportIDs
    firstgap::Int32
    sparse::Dict{Int32,Int32}
end
ExportIDs() = ExportIDs(typemax(Int32), Dict{Int32,Int32}())

# Semantic caches. Every table can be emptied between declarations without
# changing a verdict; `resetvalues!` does so when they grow large.
struct ValueTables
    evals::Memo{Entry}
    agrees::ScopeWindow
    envs::PairMemo
    trims::Memo{Entry}
    spines::SpineTable
    consts::Memo{ScopeSlot}
    projs::Memo{Entry}
    sorts::Memo{ScopeSlot}
    nats::Memo{ScopeSlot}
    rules::Memo{Entry}
    verdicts::Memo{Entry}
    failures::Memo{Entry}
    insts::PairMemo
    locals::Memo{Entry}
    checked::Memo{Entry}
    inferred::Memo{Entry}
    inferagrees::Memo{ScopeSlot}
end
function ValueTables()
    ValueTables(Memo(1 << 17), ScopeWindow(1 << 16), PairMemo(1 << 16), Memo(1 << 14),
        SpineTable(), Memo{ScopeSlot}(1 << 14), Memo(1 << 12), Memo{ScopeSlot}(1 << 8),
        Memo{ScopeSlot}(1 << 10), Memo(1 << 10), Memo(1 << 14),
        Memo(1 << 10), PairMemo(1 << 14), Memo(1 << 10), Memo(1 << 15), Memo(1 << 15), Memo{ScopeSlot}(1 << 15))
end
# Scratch tables are cleared after every inductive or quotient group.
function scratchtables()
    ValueTables(Memo(1 << 11), ScopeWindow(1 << 12), PairMemo(1 << 16), Memo(1 << 10),
        SpineTable(1 << 11), Memo{ScopeSlot}(1 << 9), Memo(1 << 9), Memo{ScopeSlot}(1 << 8),
        Memo{ScopeSlot}(1 << 6), Memo(1 << 6), Memo(1 << 10), Memo(1 << 6), PairMemo(1 << 14), Memo(1 << 8),
        Memo(1 << 10), Memo(1 << 7), Memo{ScopeSlot}(1 << 10))
end
function clear!(t::ValueTables)
    for m in (t.evals, t.rules, t.sorts, t.nats, t.checked, t.inferred,
        t.trims, t.consts, t.projs, t.verdicts, t.failures, t.locals)
        clear!(m)
    end
    clear!(t.agrees)
    clear!(t.inferagrees)
    clear!(t.envs)
    clear!(t.insts)
    clear!(t.spines)
end
# Empty scratch tables after a group; see `recycle!` for a single table.
function recycle!(t::ValueTables)
    for m in (t.evals, t.rules, t.sorts, t.nats, t.checked, t.inferred,
        t.trims, t.consts, t.projs, t.verdicts, t.failures, t.locals, t.inferagrees)
        recycle!(m)
    end
    clear!(t.agrees)
    clear!(t.envs)
    clear!(t.insts)
    recycle!(t.spines)
end

# Interned lists of Int32 values. `lists[id]` is the list with identifier `id`
# and identifier 1 is the empty list. The open-addressing table stores only
# identifiers, so it adds no traced objects and never allocates to look up.
mutable struct ListTable
    slots::Vector{Int32}
end
ListTable() = ListTable(zeros(Int32, 1 << 8))
@inline function listhash(list::Vector{Int32})::UInt64
    h = UInt64(length(list)) * 0x9e3779b97f4a7c15
    for x in list
        h = (h ⊻ (x % UInt32)) * 0xff51afd7ed558ccd
        h ⊻= h >> 32
    end
    h
end
@inline function samelist(a::Vector{Int32}, b::Vector{Int32})::Bool
    length(a) == length(b) || return false
    @inbounds for i in eachindex(a)
        a[i] == b[i] || return false
    end
    true
end
# The identifier of `list`; a copy is added to `lists` when it is new, so callers
# may pass a scratch buffer.
function internlist!(t::ListTable, lists::Vector{Vector{Int32}}, list::Vector{Int32})::Int32
    isempty(list) && return Int32(1)
    slots = t.slots
    mask = length(slots) - 1
    i = Int(listhash(list) & mask) + 1
    while true
        id = @inbounds slots[i]
        id == 0 && return newlist!(t, lists, list, i)
        samelist(@inbounds(lists[id]), list) && return id
        i = (i & mask) + 1
    end
end
@noinline function newlist!(t::ListTable, lists::Vector{Vector{Int32}}, list::Vector{Int32}, slot::Int)::Int32
    push!(lists, copy(list))
    id = Int32(length(lists))
    t.slots[slot] = id
    2 * length(lists) > length(t.slots) && growlists!(t, lists)
    id
end
function growlists!(t::ListTable, lists::Vector{Vector{Int32}})
    slots = zeros(Int32, 2 * length(t.slots))
    mask = length(slots) - 1
    for id = 2:length(lists)
        i = Int(listhash(lists[id]) & mask) + 1
        while slots[i] != 0
            i = (i & mask) + 1
        end
        slots[i] = Int32(id)
    end
    t.slots = slots
end

Base.@kwdef mutable struct ExportEnv
    const nameids::ExportIDs = ExportIDs()
    const levelids::ExportIDs = ExportIDs()
    const termids::ExportIDs = ExportIDs()
    const facts::Vector{ExprFacts} = ExprFacts[]
    const nodes::Vector{Node} = Node[]
    const names::Vector{Int32} = Int32[1]
    const parts::NamePool = NamePool()
    const fingerprints::Dict{Int32,String} = Dict()
    const levels::Vector{Int32} = [ZERO]
    const universes::Universes = Universes()
    const arguments::Vector{Vector{Int32}} = [Int32[]]
    const levelbuf::Vector{Int32} = Int32[]
    const parambuf::Vector{Int32} = Int32[]
    const argids::ListTable = ListTable()
    const literals::Vector{String} = String[]
    const numbers::Dict{Int32,Union{UInt64,BigInt}} = Dict()
    const declarations::NameTable{Declaration} = NameTable{Declaration}()
    const recursors::PooledTable{RecInfo} = PooledTable{RecInfo}()
    const structures::NameTable{StructInfo} = NameTable{StructInfo}()
    const families::PooledTable{Tuple{Int,Int,Vector{Int32}}} = PooledTable{Tuple{Int,Int,Vector{Int32}}}()
    # Inductive family, parameter count and field count of each constructor.
    const constructors::NameTable{NTuple{3,Int32}} = NameTable{NTuple{3,Int32}}()
    # Irrelevant-argument masks by head constant and argument count, see `irrelevantargs`.
    const irrelevant::Memo{ScopeSlot} = Memo{ScopeSlot}(1 << 10)
    nat::NTuple{3,Int32} = (0, 0, 0)
    bools::NTuple{3,Int32} = (0, 0, 0)
    const quot::Dict{String,Int32} = Dict()
    # Quot.mk, Quot.lift and Quot.ind once declared.
    quotmk::Int32 = 0
    quotlift::Int32 = 0
    quotind::Int32 = 0
    const native::PooledTable{Symbol} = PooledTable{Symbol}()
    const intnative::PooledTable{Symbol} = PooledTable{Symbol}()
    intctors::NTuple{2,Int32} = (0, 0)
    const stringops::Vector{Int32} = Int32[]
    # Interned universe data shared by every value.
    const substitutions::Memo{ScopeSlot} = Memo{ScopeSlot}(1 << 12)
    const substs::Vector{Subst} = [Subst(NOLEVELS, NOLEVELS)]
    const levelinsts::Memo{Entry} = Memo(1 << 12)
    const parameterlists::ListTable = ListTable()
    const parameterlistsbyid::Vector{Vector{Int32}} = [NOLEVELS]
    store::Store = Store()
    tables::ValueTables = ValueTables()
    # Inductive and quotient groups own their values and never publish handles.
    const scratch::ValueTables = scratchtables()
    const scratchstore::Store = Store(1 << 12)
    # Checking state.
    const stack::Stack{Value} = Stack{Value}()
    const exprstack::Stack{Int32} = Stack{Int32}()
    depth::Int = 0
    fuel::Int = 0
    probefuel::Int = -1
    samefuel::Int = 0
    paramsid::Int32 = 1
    params::Vector{Int32} = NOLEVELS
    nomemo::Bool = false
    # Constants of unsafe or partial declarations, which no safe declaration may use.
    const unsafenames::Set{Int32} = Set{Int32}()
    deferred::String = ""
end

@inline declparams(e::ExportEnv, d::Declaration) = @inbounds e.parameterlistsbyid[d.paramsid]
