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
Value(i::Integer) = reinterpret(Value, i % Int32)
ordinal(v::Value)::Int32 = reinterpret(Int32, v)
const NONE = Value(0)
# A marker compared only by identity; no kernel term evaluates to one.
const NOUNFOLD = Value(1)
# Placeholder for environment slots a closure never reads.
const UNUSED = Value(2)
isnone(v::Value) = iszero(ordinal(v))

# An interned environment handle. Handle zero is the empty environment.
primitive type Env 32 end
Env(i::Integer) = reinterpret(Env, i % Int32)
ordinal(env::Env)::Int32 = reinterpret(Int32, env)
const EMPTY = Env(0)
Base.isempty(env::Env) = iszero(ordinal(env))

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
    kind::UInt8
    open::Bool
    pi::Bool
    typed::Bool
    a::Int32
    b::Int32
    c::Int32
    d::Int32
end
Rec(kind::UInt8, open::Bool, a::Integer, b::Integer = 0, c::Integer = 0, d::Integer = 0) =
    Rec(kind, open, false, false, a, b, c, d)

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
@inline envsize(r::EnvRec)::Int32 = r.sizeopen & typemax(Int32)
@inline isopen(r::EnvRec)::Bool = r.sizeopen < 0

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
end
function Store(n::Int = 1 << 16)
    st = Store(Memory{Rec}(undef, n), nonevalues(n), nonevalues(n),
        nonevalues(n), nonevalues(n), fill!(Memory{UInt64}(undef, LOCAL_HISTORY), 0), 0,
        Memory{Value}(undef, 4n), 0, Memory{EnvRec}(undef, n), 0,
        fill!(Memory{DeepLookup}(undef, DEEP_LOOKUP_SLOTS), EMPTY_LOOKUP), UInt32(1), BigInt[])
    addsentinels!(st)
end
# Small stores grow faster to avoid repeated copying; large ones double to
# bound unused capacity.
@inline grownsize(n::Int) = n < 1 << 20 ? 8n : 2n
# Clear an all-zero sentinel range in an untraced array.
function zerofill!(a::Memory{T}, offset::Int = 0, count::Int = length(a) - offset) where {T}
    isbitstype(T) || throw(ArgumentError("raw clearing requires pointer-free elements"))
    0 <= offset <= length(a) && 0 <= count <= length(a) - offset || throw(BoundsError(a))
    GC.@preserve a begin
        start = Ptr{UInt8}(pointer(a)) + offset * sizeof(T)
        ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), start, 0, count * sizeof(T))
    end
    a
end
zeromemory(::Type{T}, n::Int) where {T} = zerofill!(Memory{T}(undef, n))
nonevalues(n::Int) = zeromemory(Value, n)
function addsentinels!(st::Store)::Store
    @inbounds st.recs[1] = Rec(KSENTINEL, false, 0)
    @inbounds st.recs[2] = Rec(KSENTINEL, false, 0)
    st.count = 2
    st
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
    nothing
end

# Value and environment creation take the checker, never the store, so that
# no store object stays live across the out-of-line growth calls.
@inline function newvalue!(e, r::Rec)::Value
    st = e.store
    n = st.count + Int32(1)
    n > length(st.recs) && (growvalues!(e, Int(n)); st = e.store)
    @inbounds st.recs[n] = r
    st.count = n
    Value(n)
end
@noinline function growvalues!(e, n::Int)
    st = e.store
    m = max(n, grownsize(length(st.recs)))
    st.recs = regrow(st.recs, m, st.count)
    st.whnfs, st.cores = regrowzero(st.whnfs, m), regrowzero(st.cores, m)
    st.unfoldeds, st.tys = regrowzero(st.unfoldeds, m), regrowzero(st.tys, m)
    nothing
end
function regrow(old::Memory{T}, m::Int, used::Integer) where {T}
    new = Memory{T}(undef, m)
    copyto!(new, 1, old, 1, Int(used))
    new
end
function regrowzero(old::Memory{Value}, m::Int)::Memory{Value}
    n = length(old)
    new = regrow(old, m, n)
    zerofill!(new, n)
end

# Accessors. Callers pass handles of the kind the field belongs to.
@inline rec(e, v::Value)::Rec = @inbounds e.store.recs[ordinal(v)]
@inline kind(e, v::Value)::UInt8 = rec(e, v).kind
@inline isopen(e, v::Value)::Bool = rec(e, v).open
@inline isapp(e, v::Value) = kind(e, v) == KAPP
@inline isconst(e, v::Value) = kind(e, v) == KCONST
@inline isproj(e, v::Value) = kind(e, v) == KPROJ
@inline isvar(e, v::Value) = kind(e, v) == KVAR
@inline issort(e, v::Value) = kind(e, v) == KSORT
@inline isdelayed(e, v::Value) = kind(e, v) == KDELAYED
@inline isnat(e, v::Value) = kind(e, v) in (KNAT, KBIGNAT)
@inline isstring(e, v::Value) = kind(e, v) == KSTR
@inline isbinder(e, v::Value) = kind(e, v) == KBINDER
@inline function ispi(e, v::Value)::Bool
    r = rec(e, v)
    r.kind == KBINDER && r.pi
end
@inline function islambda(e, v::Value)::Bool
    r = rec(e, v)
    r.kind == KBINDER && !r.pi
end
# Spines, constants and projections carry weak head memo fields.
@inline hasmemo(e, v::Value) = kind(e, v) in (KAPP, KCONST, KPROJ)

# Common fields.
@inline sortlevel(e, v::Value)::Int32 = rec(e, v).a
@inline constname(e, v::Value)::Int32 = rec(e, v).a
@inline constlevels(e, v::Value)::Int32 = rec(e, v).b
@inline vartype(e, v::Value)::Value = Value(rec(e, v).b)
@inline projname(e, v::Value)::Int32 = rec(e, v).a
@inline projindex(e, v::Value)::Int32 = rec(e, v).b
@inline projsource(e, v::Value)::Value = Value(rec(e, v).c)
@inline apphead(e, v::Value)::Value = Value(rec(e, v).a)
@inline nargs(e, v::Value)::Int = rec(e, v).c
@inline literal(e, v::Value)::String = e.literals[rec(e, v).a]
@inline binderbody(e, v::Value)::Int32 = rec(e, v).a
@inline binderdom(e, v::Value)::Value = Value(rec(e, v).b)
@inline binderenv(e, v::Value)::Env = Env(rec(e, v).c)
@inline bindersub(e, v::Value)::Int32 = rec(e, v).d
# Argument `j` of a spine, counted from one.
@inline function argument(e, v::Value, j::Integer)::Value
    r = rec(e, v)
    @inbounds e.store.args[r.b+j]
end
# The arguments of a spine; none for any other value.
@inline function arguments(e, v::Value)
    r = rec(e, v)
    n = r.kind == KAPP ? Int(r.c) : 0
    view(e.store.args, r.b+1:r.b+n)
end
headval(e, v::Value)::Value = isapp(e, v) ? apphead(e, v) : v
# The number of a numeral value.
function natval(e, v::Value)::Union{UInt64,BigInt}
    r = rec(e, v)
    r.kind == KBIGNAT && return e.store.bignats[r.a]
    UInt64(reinterpret(UInt32, r.a)) << 32 | UInt64(reinterpret(UInt32, r.b))
end

# Memo columns.
@inline getwhnf(e, v::Value)::Value = @inbounds e.store.whnfs[ordinal(v)]
@inline getcore(e, v::Value)::Value = @inbounds e.store.cores[ordinal(v)]
@inline getunfolded(e, v::Value)::Value = @inbounds e.store.unfoldeds[ordinal(v)]
@inline gettype(e, v::Value)::Value = @inbounds e.store.tys[ordinal(v)]
@inline setwhnf!(e, v::Value, r::Value) = (@inbounds e.store.whnfs[ordinal(v)] = r; r)
@inline setcore!(e, v::Value, r::Value) = (@inbounds e.store.cores[ordinal(v)] = r; r)
@inline setunfolded!(e, v::Value, r::Value) = (@inbounds e.store.unfoldeds[ordinal(v)] = r; r)
@inline settype!(e, v::Value, r::Value) = (@inbounds e.store.tys[ordinal(v)] = r; r)

# Environments.
@inline envrec(e, env::Env)::EnvRec = @inbounds e.store.envs[ordinal(env)]
@inline envsize(e, env::Env)::Int32 = isempty(env) ? Int32(0) : envsize(envrec(e, env))
@inline isopen(e, env::Env)::Bool = !isempty(env) && isopen(envrec(e, env))
@inline envhead(e, env::Env)::Value = envrec(e, env).head
@inline envtail(e, env::Env)::Env = envrec(e, env).tail
@inline function newenv!(e, r::EnvRec)::Env
    st = e.store
    n = st.nenvs + Int32(1)
    n > length(st.envs) && growenvs!(e, Int(n))
    @inbounds e.store.envs[n] = r
    e.store.nenvs = n
    Env(n)
end
@noinline function growenvs!(e, n::Int)
    st = e.store
    st.envs = regrow(st.envs, max(n, grownsize(length(st.envs))), st.nenvs)
    nothing
end
@inline inenv(i::Union{Int32,Int64,UInt32,UInt64}, n::Int32) = i % UInt64 < UInt64(n)
@inline inenv(i::Integer, n::Int32) = 0 <= i < n
# The value at de Bruijn index `i` (zero-based).
@inline function envget(e, env::Env, i::Integer)::Value
    inenv(i, envsize(e, env)) || reject("free de Bruijn index")
    i >= 16 ? deepenvget(e, env, i) : envvalue(e.store.envs, env, i)
end
# Read the environment chain after validating the index.
@inline function envvalue(envs::Memory{EnvRec}, env::Env, i::Integer)::Value
    j = ordinal(env)
    for _ = 1:(i>>1)
        j = ordinal((@inbounds envs[j]).skip)
    end
    if isodd(i)
        j = ordinal((@inbounds envs[j]).tail)
    end
    (@inbounds envs[j]).head
end

@noinline function deepenvget(e, env::Env, i::Integer)::Value
    st = e.store
    key = nodeword(ordinal(env), Int32(i))
    slot = Int(mix(UInt64(0), key) & UInt64(DEEP_LOOKUP_SLOTS - 1)) + 1
    entry = @inbounds st.lookups[slot]
    entry.epoch == st.lookup_epoch && entry.key == key && return entry.value
    value = envvalue(st.envs, env, i)
    @inbounds st.lookups[slot] = DeepLookup(key, value, st.lookup_epoch)
    value
end

# Reserve `n` slots at the end of the argument pool, returning the offset of
# the first. Growth replaces the pool, so callers read it afterwards.
@inline function pushargs!(e, n::Int)::Int
    st = e.store
    base = st.nargs
    base + n > length(st.args) && growargs!(e, base + n)
    e.store.nargs = base + n
    base
end
@noinline function growargs!(e, n::Int)
    st = e.store
    st.args = regrow(st.args, max(n, grownsize(length(st.args))), st.nargs)
    nothing
end

# Hashing uses the CRC32C instruction where the processor has one: one
# instruction per word, with well-spread low bits for table indexing.
@static if Sys.ARCH === :aarch64
    @inline crcstep(h::UInt32, x::UInt64)::UInt32 =
        ccall("llvm.aarch64.crc32cx", llvmcall, UInt32, (UInt32, UInt64), h, x)
elseif Sys.ARCH === :x86_64
    @inline crcstep(h::UInt32, x::UInt64)::UInt32 =
        ccall("llvm.x86.sse42.crc32.64.64", llvmcall, UInt64, (UInt64, UInt64), h, x) % UInt32
else
    @inline function crcstep(h::UInt32, x::UInt64)::UInt32
        y = (bitrotate(UInt64(h), 26) ⊻ x) * 0x9e3779b97f4a7c15
        (y ⊻ (y >> 32)) % UInt32
    end
end
# Extend the running hash `a` by the word `b`.
@inline mix(a::UInt64, b::UInt64)::UInt64 = UInt64(crcstep(a % UInt32, b))
@inline word(v::Value)::UInt64 = UInt64(reinterpret(UInt32, v))
@inline word(env::Env)::UInt64 = UInt64(reinterpret(UInt32, env))

# A stack that only grows. Truncation keeps stale entries until they are
# overwritten; growth replaces `items`, so views taken earlier keep the slots
# they cover.
mutable struct Stack{T}
    items::Memory{T}
    top::Int
end
Stack{T}() where {T} = Stack{T}(Memory{T}(undef, 1024), 0)
Base.length(s::Stack) = s.top
Base.getindex(s::Stack, i::Int) = @inbounds s.items[i]
# Room for `n` more entries above the top.
@inline function reserve!(s::Stack, n::Int)
    s.top + n <= length(s.items) || growstack!(s, s.top + n)
    nothing
end
function growstack!(s::Stack{T}, n::Int) where {T}
    items = Memory{T}(undef, max(n, 2length(s.items)))
    copyto!(items, 1, s.items, 1, s.top)
    s.items = items
end
@inline function Base.push!(s::Stack{T}, v::T) where {T}
    reserve!(s, 1)
    s.top += 1
    @inbounds s.items[s.top] = v
    s
end
truncate!(s::Stack, n::Int) = (s.top = n; nothing)
# The checker's own stacks, named by field, grow out of line so that hot
# callers keep no stack object live across a call.
@inline function reserve!(e, t::Val{F}, n::Int) where {F}
    s = getfield(e, F)::Stack
    s.top + n <= length(s.items) || growstack!(e, t, s.top + n)
    nothing
end
@noinline growstack!(e, ::Val{F}, n::Int) where {F} = (growstack!(getfield(e, F)::Stack, n); nothing)
@inline function pushstack!(e, t::Val{F}, v) where {F}
    reserve!(e, t, 1)
    s = getfield(e, F)::Stack
    s.top += 1
    @inbounds s.items[s.top] = v
    nothing
end
# The entries from slot `first` to the top.
above(s::Stack, first::Int) = view(s.items, first:s.top)
