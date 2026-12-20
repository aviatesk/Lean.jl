# Semantic values. A value is a handle into the value store: a record of
# plain integers plus memo columns. Handles are equal exactly when they
# name the same record, so identity is an integer comparison, and the store
# holds no references for the collector to trace. The store is emptied
# between declarations when the caches grow large, which invalidates every
# handle at once.

const NOLEVELS = Int32[]

# A mapping between interned parameter and level lists. Substitution ID 1 is the identity.
struct Subst
    params::Vector{Int32}
    levels::Vector{Int32}
end

# A value handle. Handle zero names no value. Handles are primitive so that
# calls pass them in registers.
primitive type Value 32 end
function Value(i::Integer)
    return reinterpret(Value, i % Int32)
end
ordinal(v::Value)::Int32 = reinterpret(Int32, v)
const NONE = Value(0)
# A marker compared only by identity; no kernel term evaluates to one.
const NOUNFOLD = Value(1)
# Placeholder for environment slots a closure never reads.
const UNUSED = Value(2)
function isnone(v::Value)
    return iszero(ordinal(v))
end

# An interned environment handle. Handle zero is the empty environment.
primitive type Env 32 end
function Env(i::Integer)
    return reinterpret(Env, i % Int32)
end
ordinal(env::Env)::Int32 = reinterpret(Int32, env)
const EMPTY = Env(0)
# Valid handles are positive 32-bit indices. Widen without a sign extension.
slotindex(v::Union{Value, Env}) = reinterpret(UInt32, v)
function Base.isempty(env::Env)
    return iszero(ordinal(env))
end

# Value kinds.
const KSORT = 0x01
const KNAT = 0x02
const KBIGNAT = 0x03
const KSTR = 0x04
const KVAR = 0x05
const KCONST = 0x06
const KPROJ = 0x07
const KAPP = 0x08
const KDELAYED = 0x09
const KBINDER = 0x0a
const KSENTINEL = 0x0b

# The immutable part of a value. The fields by kind:
#   KSORT     a = level
#   KNAT      a, b = high and low halves of the number
#   KBIGNAT   a = index into the store's big numbers
#   KSTR      a = literal index
#   KVAR      a = depth (only distinguishes printed forms), b = type
#   KCONST    a = name, b = interned universe argument list
#   KPROJ     a = structure name, b = field index, c = source
#   KAPP      a = head (a constant, local or projection), b = offset of the
#             arguments in the argument pool, c = count, d = incremental hash
#   KDELAYED  a = expression, c = environment, d = substitution
#   KBINDER   a = body expression, b = domain, c = environment,
#             d = substitution; `pi` tells Pi from lambda, and a `typed`
#             closure yields the type of its body instead of its value
# `open` records whether the value can mention a free local.
struct Rec
    flags::UInt32
    a::Int32
    b::Int32
    c::Int32
    d::Int32
end
# Store the four tags together so appending a record only needs one header store.
function Rec(kind::UInt8, open::Bool, pi::Bool, typed::Bool, a, b, c, d)
    flags = UInt32(kind) | (UInt32(open) << 8) | (UInt32(pi) << 9) | (UInt32(typed) << 10)
    return Rec(flags, Int32(a), Int32(b), Int32(c), Int32(d))
end
@inline function Base.getproperty(r::Rec, name::Symbol)
    if name === :kind
        return getfield(r, :flags) % UInt8
    elseif name === :open
        return !iszero(getfield(r, :flags) & 0x0100)
    elseif name === :pi
        return !iszero(getfield(r, :flags) & 0x0200)
    elseif name === :typed
        return !iszero(getfield(r, :flags) & 0x0400)
    end
    return getfield(r, name)
end
function Rec(kind::UInt8, open::Bool, a::Integer, b::Integer = 0, c::Integer = 0, d::Integer = 0)
    return Rec(kind, open, false, false, a, b, c, d)
end

# An interned environment node: index 0 is `head`, the rest is `tail`.
# The grandparent link halves a lookup's chain walk. The sign of `sizeopen`
# stores openness, leaving the low 31 bits for depth.
struct EnvRec
    head::Value
    tail::Env
    skip::Env
    sizeopen::Int32
end
const EMPTY_ENV_REC = EnvRec(NONE, EMPTY, EMPTY, 0)
envsize(r::EnvRec)::Int32 = r.sizeopen & typemax(Int32)
isopen(r::EnvRec)::Bool = r.sizeopen < 0

const LOCAL_HISTORY = 256

# Successful deep reads are reused within one value-store epoch.
struct DeepLookup
    key::UInt64
    value::Value
    epoch::UInt32
end
const EMPTY_LOOKUP = DeepLookup(0, NONE, 0)
const DEEP_LOOKUP_SLOTS = 1024

# Value records with memo columns, the spine argument pool and environment
# nodes. A memo column holds zero until its result is known. A delayed value
# keeps its forced value in `cores`; constants use it for the encoded delta height.
# The store arrays that grow, each in its own reserved space.
const STORE_SPACES = (:recs, :whnfs, :cores, :unfoldeds, :tys, :args, :envs)
mutable struct Store
    recs::Memory{Rec}
    whnfs::Memory{Value}
    cores::Memory{Value}
    unfoldeds::Memory{Value}
    tys::Memory{Value}
    # Last domain and interned local per shallow binder depth.
    localhistory::Memory{UInt64}
    count::Int32
    args::Memory{Value}
    nargs::Int
    envs::Memory{EnvRec}
    nenvs::Int32
    lookups::Memory{DeepLookup}
    lookup_epoch::UInt32
    bignats::Vector{BigInt}
    # Reserved storage for each growing array, by field name.
    const spaces::NamedTuple{STORE_SPACES, NTuple{7, Space}}
end
function Store(n::Int = 1 << 16)
    st = Store(
        Memory{Rec}(undef, n),
        nonevalues(n),
        nonevalues(n),
        nonevalues(n),
        nonevalues(n),
        fill!(Memory{UInt64}(undef, LOCAL_HISTORY), 0),
        0,
        Memory{Value}(undef, 4n),
        0,
        Memory{EnvRec}(undef, n),
        0,
        fill!(Memory{DeepLookup}(undef, DEEP_LOOKUP_SLOTS), EMPTY_LOOKUP),
        UInt32(1),
        BigInt[],
        NamedTuple{STORE_SPACES}(ntuple(_ -> Space(), Val(7))),
    )
    return addsentinels!(st)
end
# Small stores grow faster to avoid repeated copying; large ones double to
# bound unused capacity.
function grownsize(n::Int)
    return n < 1 << 20 ? 8n : 2n
end
# Clear an all-zero sentinel range in an untraced array.
function zerofill!(a::Memory{T}, offset::Int = 0, count::Int = length(a) - offset) where {T}
    if !(isbitstype(T))
        throw(ArgumentError("raw clearing requires pointer-free elements"))
    end
    if !(0 <= offset <= length(a) && 0 <= count <= length(a) - offset)
        throw(BoundsError(a))
    end
    GC.@preserve a begin
        start = Ptr{UInt8}(pointer(a)) + offset * sizeof(T)
        ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), start, 0, count * sizeof(T))
    end
    return a
end
function zeromemory(::Type{T}, n::Int) where {T}
    return zerofill!(Memory{T}(undef, n))
end
function nonevalues(n::Int)
    return zeromemory(Value, n)
end
function addsentinels!(st::Store)::Store
    @inbounds st.recs[1] = Rec(KSENTINEL, false, 0)
    @inbounds st.recs[2] = Rec(KSENTINEL, false, 0)
    st.count = 2
    return st
end
# Forget every value and environment. Memo columns are zeroed here so that
# new values start with unknown results.
function clear!(st::Store)
    st.lookup_epoch += UInt32(1)
    if iszero(st.lookup_epoch)
        fill!(st.lookups, EMPTY_LOOKUP)
        st.lookup_epoch = UInt32(1)
    end
    zerofill!(st.localhistory)
    for column in (st.whnfs, st.cores, st.unfoldeds, st.tys)
        zerofill!(column, 0, Int(st.count))
    end
    st.count, st.nargs, st.nenvs = 0, 0, 0
    empty!(st.bignats)
    addsentinels!(st)
    return nothing
end

# Value and environment creation take the checker, never the store, so that
# no store object stays live across the out-of-line growth calls.
function newvalue!(e, r::Rec)::Value
    st = e.store
    n = st.count + Int32(1)
    if n > length(st.recs)
        (growvalues!(e, Int(n)); st = e.store)
    end
    @inbounds st.recs[n] = r
    st.count = n
    return Value(n)
end
@noinline function growvalues!(e, n::Int)
    st = e.store
    spaces = st.spaces
    m = max(n, nextcapacity(spaces.recs, length(st.recs)))
    st.recs = lengthened(spaces.recs, st.recs, m, st.count)
    st.whnfs, st.cores = extend(spaces.whnfs, st.whnfs, m), extend(spaces.cores, st.cores, m)
    st.unfoldeds, st.tys = extend(spaces.unfoldeds, st.unfoldeds, m), extend(spaces.tys, st.tys, m)
    return nothing
end
function regrow(old::Memory{T}, m::Int, used::Integer) where {T}
    new = Memory{T}(undef, m)
    copyto!(new, 1, old, 1, Int(used))
    return new
end

# Accessors. Callers pass handles of the kind the field belongs to.
rec(e, v::Value)::Rec = @inbounds e.store.recs[slotindex(v)]
kind(e, v::Value)::UInt8 = rec(e, v).kind
isopen(e, v::Value)::Bool = rec(e, v).open
function isapp(e, v::Value)
    return kind(e, v) == KAPP
end
function isconst(e, v::Value)
    return kind(e, v) == KCONST
end
function isproj(e, v::Value)
    return kind(e, v) == KPROJ
end
function isvar(e, v::Value)
    return kind(e, v) == KVAR
end
function issort(e, v::Value)
    return kind(e, v) == KSORT
end
function isdelayed(e, v::Value)
    return kind(e, v) == KDELAYED
end
function isnat(e, v::Value)
    return kind(e, v) in (KNAT, KBIGNAT)
end
function isstring(e, v::Value)
    return kind(e, v) == KSTR
end
function isbinder(e, v::Value)
    return kind(e, v) == KBINDER
end
function ispi(e, v::Value)::Bool
    r = rec(e, v)
    return r.kind == KBINDER && r.pi
end
function islambda(e, v::Value)::Bool
    r = rec(e, v)
    return r.kind == KBINDER && !r.pi
end
# Spines, constants and projections carry weak head memo fields.
function hasmemo(e, v::Value)
    return kind(e, v) in (KAPP, KCONST, KPROJ)
end

# Common fields.
sortlevel(e, v::Value)::Int32 = rec(e, v).a
constname(e, v::Value)::Int32 = rec(e, v).a
constlevels(e, v::Value)::Int32 = rec(e, v).b
vartype(e, v::Value)::Value = Value(rec(e, v).b)
projname(e, v::Value)::Int32 = rec(e, v).a
projindex(e, v::Value)::Int32 = rec(e, v).b
projsource(e, v::Value)::Value = Value(rec(e, v).c)
apphead(e, v::Value)::Value = Value(rec(e, v).a)
nargs(e, v::Value)::Int = rec(e, v).c
literal(e, v::Value)::String = e.literals[rec(e, v).a]
binderbody(e, v::Value)::Int32 = rec(e, v).a
binderdom(e, v::Value)::Value = Value(rec(e, v).b)
# Argument `j` of a spine, counted from one.
function argument(e, v::Value, j::Integer)::Value
    r = rec(e, v)
    return @inbounds e.store.args[r.b + j]
end
# The arguments of a spine; none for any other value.
function arguments(e, v::Value)
    r = rec(e, v)
    n = r.kind == KAPP ? Int(r.c) : 0
    return view(e.store.args, (r.b + 1):(r.b + n))
end
headval(e, v::Value)::Value = isapp(e, v) ? apphead(e, v) : v
# The number of a numeral value.
function natval(e, v::Value)::Union{UInt64, BigInt}
    r = rec(e, v)
    if r.kind == KBIGNAT
        return e.store.bignats[r.a]
    end
    return UInt64(reinterpret(UInt32, r.a)) << 32 | UInt64(reinterpret(UInt32, r.b))
end

# Memo columns.
getwhnf(e, v::Value)::Value = @inbounds e.store.whnfs[slotindex(v)]
getcore(e, v::Value)::Value = @inbounds e.store.cores[slotindex(v)]
getunfolded(e, v::Value)::Value = @inbounds e.store.unfoldeds[slotindex(v)]
gettype(e, v::Value)::Value = @inbounds e.store.tys[slotindex(v)]
function setwhnf!(e, v::Value, r::Value)
    return (@inbounds e.store.whnfs[slotindex(v)] = r; r)
end
function setcore!(e, v::Value, r::Value)
    return (@inbounds e.store.cores[slotindex(v)] = r; r)
end
function setunfolded!(e, v::Value, r::Value)
    return (@inbounds e.store.unfoldeds[slotindex(v)] = r; r)
end
function settype!(e, v::Value, r::Value)
    return (@inbounds e.store.tys[slotindex(v)] = r; r)
end

# Environments.
envrec(e, env::Env)::EnvRec = @inbounds e.store.envs[slotindex(env)]
envsize(e, env::Env)::Int32 = isempty(env) ? Int32(0) : envsize(envrec(e, env))
isopen(e, env::Env)::Bool = !isempty(env) && isopen(envrec(e, env))
function newenv!(e, r::EnvRec)::Env
    st = e.store
    n = st.nenvs + Int32(1)
    if n > length(st.envs)
        growenvs!(e, Int(n))
    end
    @inbounds e.store.envs[n] = r
    e.store.nenvs = n
    return Env(n)
end
@noinline function growenvs!(e, n::Int)
    st = e.store
    st.envs = lengthened(st.spaces.envs, st.envs, max(n, nextcapacity(st.spaces.envs, length(st.envs))), st.nenvs)
    return nothing
end
function inenv(i::Union{Int32, Int64, UInt32, UInt64}, n::Int32)
    return i % UInt64 < UInt64(n)
end
function inenv(i::Integer, n::Int32)
    return 0 <= i < n
end
inenv(i::Int32, n::Int32) = (i % UInt32) < (n % UInt32)
# The value at de Bruijn index `i` (zero-based).
@inline function envget(e, env::Env, i::Integer)::Value
    if !(inenv(i, envsize(e, env)))
        reject("free de Bruijn index")
    end
    return i >= 16 ? deepenvget(e, env, i) : envvalue(e.store.envs, env, i)
end
# Read the environment chain after validating the index.
@inline function envvalue(envs::Memory{EnvRec}, env::Env, i::Integer)::Value
    j = slotindex(env)
    if i < 4
        node = @inbounds envs[j]
        if i == 0
            return node.head
        end
        j = slotindex(i < 2 ? node.tail : node.skip)
        node = @inbounds envs[j]
        return i == 3 ? (@inbounds envs[slotindex(node.tail)]).head : node.head
    end
    for _ in 1:(i >> 1)
        j = slotindex((@inbounds envs[j]).skip)
    end
    if isodd(i)
        j = slotindex((@inbounds envs[j]).tail)
    end
    return (@inbounds envs[j]).head
end

@noinline function deepenvget(e, env::Env, i::Integer)::Value
    st = e.store
    key = nodeword(ordinal(env), Int32(i))
    slot = Int(mix(UInt64(0), key) & UInt64(DEEP_LOOKUP_SLOTS - 1)) + 1
    entry = @inbounds st.lookups[slot]
    if entry.epoch == st.lookup_epoch && entry.key == key
        return entry.value
    end
    value = envvalue(st.envs, env, i)
    @inbounds st.lookups[slot] = DeepLookup(key, value, st.lookup_epoch)
    return value
end

# Reserve `n` slots at the end of the argument pool, returning the offset of
# the first. Growth replaces the pool, so callers read it afterwards.
function pushargs!(e, n::Int)::Int
    st = e.store
    base = st.nargs
    if base + n > length(st.args)
        growargs!(e, base + n)
    end
    e.store.nargs = base + n
    return base
end
@noinline function growargs!(e, n::Int)
    st = e.store
    st.args = lengthened(st.spaces.args, st.args, max(n, nextcapacity(st.spaces.args, length(st.args))), st.nargs)
    return nothing
end

# Extend the running hash `a` by the word `b`.
mix(a::UInt64, b::UInt64)::UInt64 = UInt64(crcstep(a % UInt32, b))
word(v::Value)::UInt64 = UInt64(reinterpret(UInt32, v))
word(env::Env)::UInt64 = UInt64(reinterpret(UInt32, env))

# A stack that only grows. Truncation keeps stale entries until they are
# overwritten; growth replaces `items`, so views taken earlier keep the slots
# they cover.
mutable struct Stack{T}
    items::Memory{T}
    top::Int
end
function Stack{T}() where {T}
    return Stack{T}(Memory{T}(undef, 1024), 0)
end
function Base.length(s::Stack)
    return s.top
end
function Base.getindex(s::Stack, i::Int)
    return @inbounds s.items[i]
end
# Room for `n` more entries above the top.
function reserve!(s::Stack, n::Int)
    if !(s.top + n <= length(s.items))
        growstack!(s, s.top + n)
    end
    return nothing
end
function growstack!(s::Stack{T}, n::Int) where {T}
    items = Memory{T}(undef, max(n, 2length(s.items)))
    copyto!(items, 1, s.items, 1, s.top)
    return s.items = items
end
function Base.push!(s::Stack{T}, v::T) where {T}
    reserve!(s, 1)
    s.top += 1
    @inbounds s.items[s.top] = v
    return s
end
function truncate!(s::Stack, n::Int)
    return (s.top = n; nothing)
end
# The checker's own stacks, named by field, grow out of line so that hot
# callers keep no stack object live across a call.
function reserve!(e, t::Val{F}, n::Int) where {F}
    s = getfield(e, F)::Stack
    if !(s.top + n <= length(s.items))
        growstack!(e, t, s.top + n)
    end
    return nothing
end
@noinline growstack!(e, ::Val{F}, n::Int) where {F} = (growstack!(getfield(e, F)::Stack, n); nothing)
function pushstack!(e, t::Val{F}, v) where {F}
    reserve!(e, t, 1)
    s = getfield(e, F)::Stack
    s.top += 1
    @inbounds s.items[s.top] = v
    return nothing
end
