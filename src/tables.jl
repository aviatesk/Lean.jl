# Exact linear probing; a zero payload marks a vacant slot.
struct Entry
    first::UInt64
    second::UInt32
    val::UInt32
end
struct ScopeSlot
    key::UInt64
    val::UInt64
end
# Bounded recent scopes: collisions evict, but a hit matches the full key.
struct ScopeWindow
    entries::Memory{ScopeSlot}
end
ScopeWindow(n::Int) = ScopeWindow(zeromemory(ScopeSlot, n))
clear!(m::ScopeWindow) = (zerofill!(m.entries); nothing)
@inline function memoget(m::ScopeWindow, key::UInt64, h::UInt64)::UInt64
    x = @inbounds m.entries[Int(h & (length(m.entries) - 1))+1]
    x.key == key ? x.val : UInt64(0)
end
@inline function scopeput!(m::ScopeWindow, key::UInt64, h::UInt64, v::UInt64)
    @inbounds m.entries[Int(h & (length(m.entries) - 1))+1] = ScopeSlot(key, v)
    nothing
end
mutable struct Memo{S<:Union{Entry,ScopeSlot}}
    entries::Memory{S}
    count::Int
    # The capacity a table starts with and returns to when recycled.
    base::Int
end
Memo{S}(n::Int) where {S} = Memo{S}(zeromemory(S, n), 0, n)
Memo(n::Int = 1024) = Memo{Entry}(n)
Base.length(m::Memo) = m.count
function clear!(m::Memo)
    m.count == 0 && return
    zerofill!(m.entries)
    m.count = 0
    nothing
end
# The smallest power of two that is at least `n`.
pow2ceil(n::Int) = n <= 1 ? 1 : 1 << (64 - leading_zeros(n - 1))
# Empty a scratch table. One that grew beyond what its last user needed is
# replaced by a vacant table of that size, so later clears do not rewrite
# memory that no group fills.
function recycle!(m::Memo{S}) where {S}
    n = max(m.base, pow2ceil(4m.count))
    n < length(m.entries) || return clear!(m)
    m.entries = zeromemory(S, n)
    m.count = 0
    nothing
end

@inline pairhash(a::UInt64, b::UInt32)::UInt64 = mix(mix(UInt64(0xffffffff), a), UInt64(b))
const Key = Tuple{UInt64,UInt32}
@inline keyhash(k::Key) = pairhash(k[1], k[2])
@inline scopehash(key::UInt64) = mix(UInt64(0xffffffff), key)
@inline slothash(x::Entry) = pairhash(x.first, x.second)
@inline slothash(x::ScopeSlot) = scopehash(x.key)
@inline matches(x::Entry, k::Key) = x.first == k[1] && x.second == k[2]
@inline matches(x::ScopeSlot, k::UInt64) = x.key == k
@inline makeslot(::Type{Entry}, k::Key, v::UInt32) = Entry(k[1], k[2], v)
@inline makeslot(::Type{ScopeSlot}, k::UInt64, v::UInt64) = ScopeSlot(k, v)

# The payload stored under the key, or zero.
@inline memoget(m::Memo{Entry}, key::Key, h::UInt64) = memopayload(m.entries, key, h)
@inline memoget(m::Memo{ScopeSlot}, key::UInt64, h::UInt64) = memopayload(m.entries, key, h)
@inline function memopayload(entries::Memory, key, h::UInt64)
    mask = length(entries) - 1
    i = (h & mask) % Int + 1
    @inbounds while true
        x = entries[i]
        matches(x, key) && return x.val
        iszero(x.val) && return x.val
        i = (i & mask) + 1
    end
end
# Store a nonzero payload and tell the caller if the table needs to grow.
@inline function memoput!(m::Memo{S}, key, h::UInt64, v)::Bool where {S}
    entries = m.entries
    mask = length(entries) - 1
    i = (h & mask) % Int + 1
    x = makeslot(S, key, v)
    @inbounds while true
        old = entries[i]
        if iszero(old.val)
            entries[i] = x
            m.count += 1
            return 2m.count > length(entries)
        end
        if matches(old, key)
            entries[i] = x
            return false
        end
        i = (i & mask) + 1
    end
end
function grow!(m::Memo{S}) where {S}
    old = m.entries
    entries = zeromemory(S, grownsize(length(old)))
    mask = length(entries) - 1
    for x in old
        iszero(x.val) && continue
        i = (slothash(x) & mask) % Int + 1
        while !iszero(@inbounds entries[i].val)
            i = (i & mask) + 1
        end
        @inbounds entries[i] = x
    end
    m.entries = entries
    nothing
end

# Exact memo for two handles packed into one word. The epoch makes a clear
# of even a large table constant time without changing any live key.
struct PairSlot
    key::UInt64
    val::UInt32
    epoch::UInt32
end
mutable struct PairMemo
    slots::Memory{PairSlot}
    epoch::UInt32
    count::Int
end
PairMemo(n::Int) = PairMemo(zeromemory(PairSlot, n), UInt32(1), 0)
Base.length(m::PairMemo) = m.count
function clear!(m::PairMemo)
    m.epoch += UInt32(1)
    if iszero(m.epoch)
        zerofill!(m.slots)
        m.epoch = UInt32(1)
    end
    m.count = 0
    nothing
end
# Return the existing payload or zero and the slot where the key belongs.
@inline function pairlookup(m::PairMemo, key::UInt64)::Tuple{UInt32,Int}
    slots, epoch = m.slots, m.epoch
    mask = length(slots) - 1
    i = (mix(UInt64(0xffffffff), key) & mask) % Int + 1
    @inbounds while true
        x = slots[i]
        x.epoch != epoch && return UInt32(0), i
        x.key == key && return x.val, i
        i = (i & mask) + 1
    end
end
# The supplied slot must still be vacant in the current epoch.
@inline function pairinsert!(m::PairMemo, key::UInt64, slot::Int, val::UInt32)::Bool
    @inbounds m.slots[slot] = PairSlot(key, val, m.epoch)
    m.count += 1
    2m.count > length(m.slots)
end
function grow!(m::PairMemo)
    old = m.slots
    m.slots = zeromemory(PairSlot, grownsize(length(old)))
    mask = length(m.slots) - 1
    for x in old
        x.epoch == m.epoch || continue
        i = (mix(UInt64(0xffffffff), x.key) & mask) % Int + 1
        while (@inbounds m.slots[i]).epoch == m.epoch
            i = (i & mask) + 1
        end
        @inbounds m.slots[i] = x
    end
    nothing
end

# Typed access to the table named by `t`, a field of the checker's tables.
# A value or environment payload is its handle; a flag is stored as one plus
# its value so that zero still means absent.
@inline table(e, ::Val{F}) where {F} = getfield(e.tables, F)
@noinline growtable!(e, t::Val) = grow!(table(e, t))
@inline getvalue(e, t::Val, k::Union{Key,UInt64}, h::UInt64)::Value = Value(memoget(table(e, t), k, h) % Int32)
@inline function putvalue!(e, t::Val, k::Key, h::UInt64, v::Value)::Value
    memoput!(table(e, t), k, h, word(v) % UInt32) && growtable!(e, t)
    v
end
@inline function putvalue!(e, t::Val, k::UInt64, h::UInt64, v::Value)::Value
    memoput!(table(e, t), k, h, word(v)) && growtable!(e, t)
    v
end
@inline getenv(e, t::Val, k::Key, h::UInt64)::Env = Env(memoget(table(e, t), k, h) % Int32)
@inline function putenv!(e, t::Val, k::Key, h::UInt64, env::Env)::Env
    memoput!(table(e, t), k, h, word(env) % UInt32) && growtable!(e, t)
    env
end
# The flag stored under the key: -1 when absent, else 0 or 1.
@inline getflag(e, t::Val, k::Key, h::UInt64)::Int = memoget(table(e, t), k, h) % Int - 1
@inline function putflag!(e, t::Val, k::Key, h::UInt64, r::Bool)
    memoput!(table(e, t), k, h, UInt32(r) + UInt32(1)) && growtable!(e, t)
    nothing
end

# Keys.
@inline nodeword(a::Int32, b::Int32) = UInt64(reinterpret(UInt32, a)) << 32 | UInt64(reinterpret(UInt32, b))
# An expression evaluated or inferred in an interned environment.
@inline EnvKey(id::Int32, s::Int32, env::Env)::Key = (nodeword(id, s), word(env) % UInt32)
@inline ClosedKey(id::Int32, s::Int32)::Key = (nodeword(id, s), UInt32(0))
# A pair of values, ordered as given.
@inline PairKey(a::Value, b::Value)::Key = (word(a), word(b) % UInt32)
# An environment restricted to the slots named by a mask.
@inline TrimKey(env::Env, mask::UInt64)::Key = (mask, word(env) % UInt32)
# A projection out of a value.
@inline ProjKey(source::Value, name::Int32, index::Int32)::Key = (nodeword(name, index), word(source) % UInt32)
# A computation rule of a recursor for a constructor at universe arguments.
@inline RuleKey(rec::Int32, ctor::Int32, levels::Int32)::Key = (nodeword(rec, ctor), reinterpret(UInt32, levels))
# A local introduced at a binder depth for a domain.
@inline LocalKey(depth::Int, dom::Value)::Key = (UInt64(depth), word(dom) % UInt32)

# Interned neutral spines, probed without building the argument vector.
# Each nonzero slot packs the hash in the low half and the app handle above it.
mutable struct SpineTable
    slots::Memory{UInt64}
    count::Int
    base::Int
end
SpineTable(n::Int = 1 << 14) = SpineTable(zeromemory(UInt64, n), 0, n)
function clear!(t::SpineTable)
    t.count == 0 && return
    zerofill!(t.slots)
    t.count = 0
end
# As `recycle!` for a `Memo`.
function recycle!(t::SpineTable)
    n = max(t.base, pow2ceil(4t.count))
    n < length(t.slots) || return clear!(t)
    t.slots = zeromemory(UInt64, n)
    t.count = 0
    nothing
end
