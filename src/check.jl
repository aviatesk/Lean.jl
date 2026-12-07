function checkgroup!(env, kind, data, checkbody = true)
    if unsafedecl(kind, data)
        return deferunsafe!(env, data)
    end
    checkdecl!(env, kind, data, checkbody)
    return matchprimitive!(env, kind, data)
end

function checkstream(io::IO)
    checked = Ref(0)
    readexport(io) do env, kind, data
        checkgroup!(env, kind, data)
        return checked[] += 1
    end
    return checked[]
end

"""
    check(io::IO) -> Int
    check(path::AbstractString; jobs::Integer=1) -> Int

Verify a Lean export in NDJSON format and return the number of declaration
groups checked. Each call starts with a fresh kernel environment. An input stream
is read from its current position and left open.

File inputs can use parallel verification with `jobs` up to
`Threads.nthreads()`. Invalid or unsupported exports throw a [`Verdict`](@ref).
"""
check(io::IO) = onlargestack(() -> checkstream(io))

function check(path::AbstractString; jobs::Integer = 1)
    if !(1 <= jobs <= Threads.nthreads())
        throw(ArgumentError("jobs must be between 1 and $(Threads.nthreads())"))
    end
    return jobs == 1 ? open(check, path) : checkparallel(path, jobs)
end

function checkargs(args)
    if isempty(args)
        check(stdin)
    elseif length(args) == 1
        check(only(args))
    elseif length(args) == 3 && first(args) == "--jobs"
        jobs = tryparse(Int, args[2])
        if isnothing(jobs)
            throw(ArgumentError("--jobs requires an integer"))
        end
        check(args[3]; jobs)
    else
        throw(ArgumentError("usage: check.jl [export.ndjson] | check.jl --jobs N export.ndjson"))
    end
end

# CLI exit codes distinguish rejected exports from unexpected internal errors.
function main(args)
    try
        checkargs(args)
        return 0
    catch err
        if err isa Verdict
            showerror(stderr, err)
            println(stderr)
            return err.code
        end
        Base.showerror(stderr, err, catch_backtrace())
        println(stderr)
        return 3
    end
end
