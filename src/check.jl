function checkgroup!(env, kind, data, checkbody=true)
    checkdecl!(env, kind, data, checkbody)
    if kind == "inductive"
        for id in groupnames(env, kind, data)
            recordtelescope!(env, id)
        end
    else
        recordtelescope!(env, name(env, data["name"]))
    end
    matchprimitive!(env, kind, data)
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
function check(io::IO)
    checked = Ref(0)
    readexport(io) do env, kind, data
        checkgroup!(env, kind, data)
        checked[] += 1
    end
    return checked[]
end

function check(path::AbstractString; jobs::Integer=1)
    1 <= jobs <= Threads.nthreads() ||
        throw(ArgumentError("jobs must be between 1 and $(Threads.nthreads())"))
    return jobs == 1 ? open(check, path) : checkparallel(path, jobs)
end
