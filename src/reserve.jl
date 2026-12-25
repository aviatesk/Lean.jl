# Memory outside the collector's heap, for large arrays without references.
#
# A `Space` reserves a range of addresses up front and makes a prefix of it
# usable as its array grows. Elements never move, so an address stays valid for
# as long as the space is alive, and memory that was never written reads as zero.

const COMMIT_GRANULE = 1 << 21

@static if Sys.iswindows()
    const MEM_COMMIT, MEM_RESERVE, MEM_RELEASE = 0x00001000, 0x00002000, 0x00008000
    const PAGE_NOACCESS, PAGE_READWRITE = 0x01, 0x04
    function virtualalloc(p::Ptr{UInt8}, bytes::Int, kind::UInt32, access::UInt8)
        return ccall(
            (:VirtualAlloc, "kernel32"), stdcall, Ptr{UInt8},
            (Ptr{UInt8}, Csize_t, UInt32, UInt32), p, bytes, kind, access,
        )
    end
    reserverange(bytes::Int)::Ptr{UInt8} = virtualalloc(Ptr{UInt8}(C_NULL), bytes, MEM_RESERVE, PAGE_NOACCESS)
    function commitrange(p::Ptr{UInt8}, bytes::Int)::Bool
        return virtualalloc(p, bytes, MEM_COMMIT, PAGE_READWRITE) != C_NULL
    end
    function unmap(p::Ptr{UInt8}, ::Int)
        ccall((:VirtualFree, "kernel32"), stdcall, Cint, (Ptr{UInt8}, Csize_t, UInt32), p, 0, MEM_RELEASE)
        return nothing
    end
else
    const PROT_NONE, PROT_READ_WRITE = Cint(0), Cint(3)
    # Private anonymous memory, without swap reservation on Linux.
    const MAP_RESERVE = Sys.islinux() ? Cint(0x4022) : Cint(0x1002)
    function reserverange(bytes::Int)::Ptr{UInt8}
        p = ccall(
            :mmap, Ptr{UInt8}, (Ptr{UInt8}, Csize_t, Cint, Cint, Cint, Int64),
            C_NULL, bytes, PROT_NONE, MAP_RESERVE, Cint(-1), Int64(0),
        )
        return p == Ptr{UInt8}(typemax(UInt)) ? Ptr{UInt8}(C_NULL) : p
    end
    function commitrange(p::Ptr{UInt8}, bytes::Int)::Bool
        return ccall(:mprotect, Cint, (Ptr{UInt8}, Csize_t, Cint), p, bytes, PROT_READ_WRITE) == 0
    end
    unmap(p::Ptr{UInt8}, bytes::Int) = (ccall(:munmap, Cint, (Ptr{UInt8}, Csize_t), p, bytes); nothing)
end

mutable struct Space
    base::Ptr{UInt8}
    const reserved::Int
    # The readable and writable prefix, in bytes.
    usable::Int
    # The space that this one is a part of, if any. Only a whole space is unmapped.
    const whole::Union{Nothing, Space}
end
# Reserve room for `limit` bytes with the first `bytes` usable.
function Space(limit::Int, bytes::Int = limit)
    p = reserverange(limit)
    if p == C_NULL
        error("cannot reserve $limit bytes of address space")
    end
    space = finalizer(release!, Space(p, limit, 0, nothing))
    ensure!(space, bytes)
    return space
end
# Part `i` of `n` equal parts of a space, counted from zero. Its prefix grows on its own.
function subspace(whole::Space, i::Int, n::Int)
    bytes = whole.reserved ÷ n
    return Space(whole.base + i * bytes, bytes, 0, whole)
end
# Unmap the space at once instead of waiting for its finalizer.
function release!(space::Space)
    if space.base != C_NULL
        unmap(space.base, space.reserved)
        space.base = Ptr{UInt8}(C_NULL)
        space.usable = 0
    end
    return nothing
end

# Make at least the first `bytes` usable. Growing by an eighth keeps calls rare and the unused tail short.
function ensure!(space::Space, bytes::Int)
    if bytes <= space.usable
        return nothing
    end
    if bytes > space.reserved
        decline("memory limit")
    end
    wanted = max(bytes, space.usable + space.usable >> 3)
    target = min(space.reserved, cld(wanted, COMMIT_GRANULE) * COMMIT_GRANULE)
    if !commitrange(space.base + space.usable, target - space.usable)
        decline("out of memory")
    end
    space.usable = target
    return nothing
end

# Zero a whole space. On Linux dropping its pages does that, and returns the memory to the system.
const MADV_DONTNEED = Cint(4)
const DROP_THRESHOLD = 1 << 20
function wipe!(space::Space)
    @static if Sys.islinux()
        if space.usable >= DROP_THRESHOLD
            ccall(:madvise, Cint, (Ptr{UInt8}, Csize_t, Cint), space.base, space.usable, MADV_DONTNEED)
            return nothing
        end
    end
    ccall(:memset, Ptr{Cvoid}, (Ptr{UInt8}, Cint, Csize_t), space.base, 0, space.usable)
    return nothing
end

# A vector without references that never moves as it grows, so callers may keep its address.
mutable struct Column{T} <: DenseVector{T}
    const ptr::Ptr{T}
    length::Int
    const space::Space
end
function Column{T}(limit::Int) where {T}
    if !isbitstype(T)
        throw(ArgumentError("a column cannot hold references"))
    end
    space = Space(limit * sizeof(T), 0)
    return Column{T}(Ptr{T}(space.base), 0, space)
end
Base.size(c::Column) = (c.length,)
Base.length(c::Column) = c.length
Base.IndexStyle(::Type{<:Column}) = IndexLinear()
Base.elsize(::Type{Column{T}}) where {T} = sizeof(T)
Base.unsafe_convert(::Type{Ptr{T}}, c::Column{T}) where {T} = c.ptr
Base.@propagate_inbounds function Base.getindex(c::Column, i::Int)
    @boundscheck checkbounds(c, i)
    return unsafe_load(c.ptr, i)
end
Base.@propagate_inbounds function Base.setindex!(c::Column{T}, x, i::Int) where {T}
    @boundscheck checkbounds(c, i)
    unsafe_store!(c.ptr, convert(T, x), i)
    return c
end
# New elements are unspecified, as for a `Vector`.
function Base.resize!(c::Column{T}, n::Int) where {T}
    if n * sizeof(T) > c.space.usable
        ensure!(c.space, n * sizeof(T))
    end
    c.length = n
    return c
end
function Base.push!(c::Column{T}, x) where {T}
    n = c.length + 1
    resize!(c, n)
    unsafe_store!(c.ptr, convert(T, x), n)
    return c
end
