import Lean

function main(args)
    try
        if isempty(args)
            Lean.check(stdin)
        elseif length(args) == 1
            Lean.check(only(args))
        elseif length(args) == 3 && first(args) == "--jobs"
            jobs = tryparse(Int, args[2])
            isnothing(jobs) && throw(ArgumentError("--jobs requires an integer"))
            Lean.check(args[3]; jobs)
        else
            throw(ArgumentError("usage: check.jl [export.ndjson] | check.jl --jobs N export.ndjson"))
        end
        return 0
    catch err
        if err isa Lean.Verdict
            showerror(stderr, err)
            println(stderr)
            return err.code
        end
        Base.showerror(stderr, err, catch_backtrace())
        println(stderr)
        return 3
    end
end

exit(main(ARGS))
