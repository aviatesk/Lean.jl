using JuliaFormatter: format

include(joinpath(@__DIR__, "check_style.jl"))

if !(ARGS in (String[], ["--check"]))
    error("usage: format.jl [--check]")
end
root = normpath(joinpath(@__DIR__, ".."))
paths = joinpath.(root, ("src", "test", "bench", "bin", "tools"))
check = !isempty(ARGS)
pre = (:tailshortcircuit, :valueshortcircuit)
tails = filter(v -> v.rule in pre, StyleCheck.check_repository(root))
for v in tails
    println(stderr, "$(v.path):$(v.line): $(v.rule): $(v.message)")
end
if !(isempty(tails))
    exit(1)
end
# Some transforms enable others on the next pass (a long-form definition made from a
# short one receives its `return` only then), so write mode repeats until nothing changes.
const MAX_PASSES = 4

function formatfixpoint(paths)
    for _ in 1:MAX_PASSES
        if format(paths)
            return true
        end
    end
    return false
end

unchanged = check ? format(collect(paths); overwrite = false, verbose = true) : formatfixpoint(collect(paths))
if !unchanged
    if !check
        println(stderr, "formatting did not reach a fixed point in $MAX_PASSES passes")
    end
    exit(1)
end
exit(StyleCheck.main(String[]))
