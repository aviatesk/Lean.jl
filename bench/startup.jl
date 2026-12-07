# Run in a fresh single-threaded process to measure first and subsequent checks.
const startup_cpu = ccall(:clock, Clong, ()) / 1e6
using Lean
const loaded_cpu = ccall(:clock, Clong, ()) / 1e6

function measure(path)
    start = ccall(:clock, Clong, ())
    stats = @timed Lean.check(path)
    cpu = (ccall(:clock, Clong, ()) - start) / 1e6
    return (; cpu, compile_elapsed = stats.compile_time, groups = stats.value)
end

if !(length(ARGS) == 1)
    error("usage: startup.jl export.ndjson")
end
first_check = measure(only(ARGS))
GC.gc()
warm_check = measure(only(ARGS))
if !(first_check.groups == warm_check.groups)
    error("inconsistent number of declaration groups")
end
println("startup CPU seconds = ", startup_cpu)
println("using Lean CPU seconds = ", loaded_cpu - startup_cpu)
println("first check = ", first_check)
println("warm check = ", warm_check)
