using JuliaProject

@inline function scalarnewline(chunk,start)
    @inbounds for i in start:sizeof(chunk)
        codeunit(chunk,i) == 0x0a && return i
    end
    0
end

# Compare 16 bytes, then pack each matching byte into one nibble. On
# AArch64 the shift and narrow map to NEON; the unaligned load stays within
# the current chunk. The low bit of each nibble marks a line ending.
mutable struct NibbleFinder
    offset::Int
    bits::UInt64
end
const NIBBLE_IR = """
        %p = inttoptr i64 %0 to ptr
        %b = load <16 x i8>, ptr %p, align 1
        %m = icmp eq <16 x i8> %b, <$(join(fill("i8 10",16),", "))>
        %full = sext <16 x i1> %m to <16 x i8>
        %w = bitcast <16 x i8> %full to <8 x i16>
        %r = lshr <8 x i16> %w, <$(join(fill("i16 4",8),", "))>
        %narrow = trunc <8 x i16> %r to <8 x i8>
        %nibbles = bitcast <8 x i8> %narrow to i64
        ret i64 %nibbles
    """
@inline nibbles16(addr::UInt) = Base.llvmcall(NIBBLE_IR,UInt64,Tuple{UInt},addr) & 0x1111111111111111
function (s::NibbleFinder)(chunk,start)
    if start == 1
        s.offset = 1
        s.bits = 0
    end
    while s.bits == 0
        if s.offset+15 > sizeof(chunk)
            return JuliaProject.findnewline(chunk,max(start,s.offset))
        end
        GC.@preserve chunk s.bits = nibbles16(UInt(pointer(chunk,s.offset)))
        s.offset += 16
    end
    pos = trailing_zeros(s.bits) >> 2
    s.bits &= s.bits-UInt64(1)
    s.offset-16+pos
end

function workload(mode,path,newline)
    open(path) do io
        if mode == "import"
            e = JuliaProject.readexport((e,kind,data)->nothing,io,newline)
            return length(e.nodes)
        end
        count = Ref(0)
        JuliaProject.eachrecord(io,newline) do record
            count[] += 1
        end
        count[]
    end
end

# POSIX clock() reports process user + system CPU time in microseconds.
cpuclock() = ccall(:clock,Clong,()) / 1e6
function compare(path,repeats)
    repeats >= 1 || error("positive number of repeats required")
    for mode in ("scan","import")
        methods = (("scalar",scalarnewline),("memchr",JuliaProject.findnewline))
        if Sys.ARCH == :aarch64 && Base.ENDIAN_BOM == 0x04030201
            methods = (methods...,("nibbles16",NibbleFinder(1,0)))
        end
        expected = workload(mode,path,scalarnewline)
        @assert all(workload(mode,path,f) == expected for (_,f) in methods)
        samples = Dict(name=>Float64[] for (name,_) in methods)
        for i in 1:repeats
            for (name,f) in (isodd(i) ? methods : reverse(methods))
                GC.gc()
                start = cpuclock()
                count = workload(mode,path,f)
                elapsed = cpuclock()-start
                count == expected || error("mismatched workload")
                push!(samples[name],elapsed)
            end
        end
        for (name,_) in methods
            println(mode," ",name," count=",expected," CPU_seconds=",samples[name])
        end
    end
end

compare(ARGS[1],length(ARGS)==2 ? parse(Int,ARGS[2]) : 5)
