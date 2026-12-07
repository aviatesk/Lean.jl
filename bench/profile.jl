using Lean, Profile

function allocationstack(sample, src)
    stack = String[]
    for frame in sample.stacktrace
        dirname(String(frame.file)) == src || continue
        location = string(frame.func, "@", basename(String(frame.file)), ":", frame.line)
        !isempty(stack) && last(stack) == location && continue
        push!(stack, location)
        length(stack) == 10 && break
    end
    return stack
end

function allocationcallers(src, typename)
    callers = Dict{String,Int}()
    for sample in Profile.Allocs.fetch().allocs
        string(sample.type) == typename || continue
        stack = allocationstack(sample, src)
        isempty(stack) && continue
        chain = join(stack, " <- ")
        callers[chain] = get(callers, chain, 0) + 1
    end
    println("samples\tkernel call path (innermost first)")
    for (chain, count) in Iterators.take(sort!(collect(callers), by = last, rev = true), 30)
        println(count, '\t', chain)
    end
    println("matched samples = ", sum(values(callers); init = 0))
end

function allocationrows(src, rate)
    rows = Dict{Tuple{String,Int,String},Tuple{Int,Int}}()
    for sample in Profile.Allocs.fetch().allocs
        i = findfirst(frame -> dirname(String(frame.file)) == src, sample.stacktrace)
        isnothing(i) && continue
        frame = sample.stacktrace[i]
        key = (basename(String(frame.file)), frame.line, string(sample.type))
        bytes, count = get(rows, key, (0, 0))
        rows[key] = (bytes + sample.size, count + 1)
    end
    println("sampled bytes\tsamples\tallocation type\tfirst kernel frame (sample rate ", rate, ")")
    for ((file, line, type), (bytes, count)) in Iterators.take(sort!(collect(rows), by = last, rev = true), 30)
        println(bytes, '\t', count, '\t', type, '\t', file, ':', line)
    end
end

function allocations(path, typename = nothing)
    Profile.Allocs.clear()
    rate = 0.00005
    Profile.Allocs.@profile sample_rate = rate Lean.check(path)
    src = dirname(pathof(Lean))
    isnothing(typename) ? allocationrows(src, rate) : allocationcallers(src, typename)
    return nothing
end

function declarationid(env, kind, data)
    kind == "inductive" && return first(Lean.groupnames(env, kind, data))
    Lean.name(env, Lean.declname(data))
end

function declarations(path)
    samples = Tuple{Int64,Int,Int32}[]
    env = open(path) do io
        Lean.readexport(io) do env, kind, data
            start = ccall(:clock, Clong, ())
            bytes = @allocated Lean.checkgroup!(env, kind, data)
            elapsed = ccall(:clock, Clong, ()) - start
            id = declarationid(env, kind, data)
            push!(samples, (elapsed, bytes, id))
        end
    end
    sort!(samples, by = first, rev = true)
    println("CPU seconds\tallocated bytes\tdeclaration")
    for (ticks, bytes, id) in Iterators.take(samples, 30)
        println(ticks / 1e6, '\t', bytes, '\t', Lean.qualified(env, id))
    end
    println("total CPU seconds inside ", length(samples), " declaration groups = ",
        sum(first, samples; init = Int64(0)) / 1e6)
end

function run(mode, path)
    open(path) do io
        if mode == "import"
            Lean.readexport((env, kind, data) -> nothing, io)
        elseif mode == "check"
            Lean.check(io)
        else
            error("expected import or check")
        end
    end
    nothing
end

length(ARGS) in (2, 3) || error("expected MODE PATH [ALLOCATION_TYPE]")
mode, path = ARGS
length(ARGS) == 3 && mode != "allocations" && error("a type filter requires allocations mode")
if mode in ("declarations", "allocations")
    Lean.check(path)
    GC.gc()
    mode == "declarations" ? declarations(path) : allocations(path, length(ARGS) == 3 ? ARGS[3] : nothing)
    exit()
end
run(mode, path)
GC.gc()
start_cpu = ccall(:clock, Clong, ())
@time @profile run(mode, path)
println("sampled process CPU seconds = ", (ccall(:clock, Clong, ()) - start_cpu) / 1e6)
Profile.print(format = :flat, sortedby = :count, mincount = 3)
