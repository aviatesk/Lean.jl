# Run in a fresh single-threaded process with the package already precompiled.
const startup_cpu = ccall(:clock,Clong,()) / 1e6
using JuliaProject
const loaded_cpu = ccall(:clock,Clong,()) / 1e6

function measure(path)
    start = ccall(:clock,Clong,())
    stats = @timed open(JuliaProject.check,path)
    cpu = (ccall(:clock,Clong,())-start) / 1e6
    (; cpu, compile_elapsed=stats.compile_time, groups=stats.value)
end

length(ARGS) == 1 || error("usage: startup.jl export.ndjson")
first_check = measure(only(ARGS))
GC.gc()
warm_check = measure(only(ARGS))
first_check.groups == warm_check.groups || error("inconsistent number of declaration groups")
println("startup CPU seconds = ",startup_cpu)
println("using JuliaProject CPU seconds = ",loaded_cpu-startup_cpu)
println("first check = ",first_check)
println("warm check = ",warm_check)
