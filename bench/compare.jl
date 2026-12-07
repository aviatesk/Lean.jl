# Compare one complete export in fresh, single-threaded checker processes.
#
#     julia --startup-file=no bench/compare.jl EXPORT [--julia PATH] [--nano PATH] [--runs N]
#         [--metric cpu|instructions] [--cpu N] [--event EVENT] [--max-ratio R]
#
# The exit status is 0 when Lean.jl meets the target and 1 otherwise.

const ROOT = dirname(@__DIR__)
const DEFAULTS = Dict("--julia" => "julia", "--nano" => "nl-fast", "--runs" => "3", "--metric" => "cpu",
    "--event" => "instructions:u")
const OPTIONS = union(keys(DEFAULTS), ("--cpu", "--max-ratio"))

usage(message) = (println(stderr, "compare.jl: ", message); exit(2))
fail(message) = (println(stderr, message); exit(1))

# The export path and the option values, with defaults filled in.
function parseargs(args)
    options, exports = copy(DEFAULTS), String[]
    i = 1
    while i <= length(args)
        if startswith(args[i], "--")
            args[i] in OPTIONS || usage("unknown option $(args[i])")
            i < length(args) || usage("$(args[i]) needs a value")
            options[args[i]] = args[i+1]
            i += 2
        else
            push!(exports, args[i])
            i += 1
        end
    end
    length(exports) == 1 || usage("expected one export")
    return only(exports), options
end

# The ratio Lean.jl must meet and whether it must beat nano-lean strictly.
function target(options)
    metric = options["--metric"]
    metric in ("cpu", "instructions") || usage("--metric must be cpu or instructions")
    strict = !haskey(options, "--max-ratio") && metric == "instructions"
    default = metric == "instructions" ? "1.0" : "1.2"
    ratio = parse(Float64, get(options, "--max-ratio", default))
    parse(Int, options["--runs"]) >= 1 && isfinite(ratio) && ratio > 0 ||
        usage("runs and max-ratio must be positive and finite")
    return ratio, strict
end

# Both checker commands, pinned to the requested CPU when there is one.
function commands(path, options)
    check = joinpath(ROOT, "bin", "check.jl")
    lean = `$(options["--julia"]) --startup-file=no --threads=1 --project=$ROOT $check $path`
    nano = `$(options["--nano"]) $path -j 1 --no-cache`
    haskey(options, "--cpu") || return ["Lean.jl" => lean, "nano-lean" => nano]
    cpu = options["--cpu"]
    success(`taskset -c $cpu true`) || usage("--cpu must be a Linux CPU available to this process")
    return ["Lean.jl" => `taskset -c $cpu $lean`, "nano-lean" => `taskset -c $cpu $nano`]
end

checkerenv(cmd) = addenv(cmd, "JULIA_NUM_THREADS" => "1", "LC_ALL" => "C")

# User plus system CPU seconds of all waited-for child processes (Linux `struct rusage`).
function childcpu()
    usage = zeros(Int64, 18)
    ccall(:getrusage, Cint, (Cint, Ptr{Int64}), -1, usage) == 0 || error("getrusage failed")
    return usage[1] + usage[3] + (usage[2] + usage[4]) / 1e6
end

function measurecpu(cmd)
    cpu, wall = childcpu(), time()
    success(checkerenv(cmd)) || fail("$(cmd.exec[1]) failed. No pass or speed ratio recorded.")
    return childcpu() - cpu, time() - wall
end

# A perf CSV row with a numeric count and a coverage field.
countrow(r) = length(r) >= 5 && !isempty(r[1]) && all(isdigit, r[1])

# The single instruction count perf reports for the command at 95% coverage or more.
function measureinstructions(cmd, event)
    log = tempname()
    try
        run(checkerenv(`perf stat --no-big-num -x , -o $log -e $event -- $cmd`))
        rows = [split(line, ',') for line in eachline(log)]
        counters = [(parse(Int, r[1]), parse(Float64, r[5])) for r in rows if countrow(r)]
        length(counters) == 1 && counters[1][1] > 0 && 95 <= counters[1][2] <= 100 && return counters[1][1]
    catch err
        err isa ProcessFailedException || rethrow()
        fail("$(cmd.exec[1]) or perf failed. No score recorded.")
    finally
        rm(log; force = true)
    end
    fail(
        "Expected one positive instruction count at 95% coverage or more. Use --event to select the pinned core's PMU."
    )
end

function sample(name, cmd, run, options)
    if options["--metric"] == "instructions"
        value = measureinstructions(cmd, options["--event"])
        println(name, " run ", run, ": ", grouped(value), " instructions")
    else
        value, wall = measurecpu(cmd)
        println(name, " run ", run, ": ", round(value; digits = 3), " CPU s, ", round(wall; digits = 3), " wall s")
    end
    flush(stdout)
    return value
end

# An instruction count with thousands separators.
grouped(n) = replace(string(round(Int, n)), r"(?<=\d)(?=(\d{3})+$)" => ",")
shown(metric, x) = metric == "instructions" ? grouped(x) * " instructions" : "$(round(x; digits = 3)) CPU s"

function median(xs)
    s = sort(xs)
    n = length(s)
    return isodd(n) ? s[(n+1)÷2] : (s[n÷2] + s[n÷2+1]) / 2
end

# Medians per checker; the order alternates between runs.
function medians(cmds, options)
    samples = Dict(name => Float64[] for (name, _) in cmds)
    for run = 1:parse(Int, options["--runs"])
        for (name, cmd) in (isodd(run) ? cmds : reverse(cmds))
            push!(samples[name], sample(name, cmd, run, options))
        end
    end
    return Dict(name => median(values) for (name, values) in samples)
end

function main(args)
    path, options = parseargs(args)
    ratio, strict = target(options)
    metric = options["--metric"]
    metric == "instructions" && !haskey(options, "--cpu") && usage("instruction measurements require --cpu")
    m = medians(commands(path, options), options)
    foreach(name -> println(name, " median: ", shown(metric, m[name])), ("Lean.jl", "nano-lean"))
    measured = m["Lean.jl"] / m["nano-lean"]
    println("median ", metric, " ratio ", round(measured; digits = 3), ", target ", strict ? "<" : "<=", " ", ratio)
    return (strict ? m["Lean.jl"] >= m["nano-lean"] : measured > ratio) ? 1 : 0
end

exit(main(ARGS))
