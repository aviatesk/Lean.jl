using JuliaFormatter: format

ARGS in (String[], ["--check"]) || error("usage: format.jl [--check]")
root = normpath(joinpath(@__DIR__, "..", ".."))
paths = joinpath.(root, ("src", "test", "bench", "bin", "scripts", "tools/formatter/format.jl"))
check = !isempty(ARGS)
unchanged = format(collect(paths); overwrite = !check, verbose = check)
exit(check && !unchanged ? 1 : 0)
