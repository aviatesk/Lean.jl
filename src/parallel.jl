# Every worker checks signatures and transparent definitions in export order.
# Only opaque bodies can be deferred. Later declarations see their checked
# types as assumptions until the worker assigned their bodies verifies them.
function checkpartition(data, worker, jobs)
    checked = Ref(0)
    assigned = Ref(0)
    readexport(IOBuffer(data; read = true, write = false)) do env, kind, decl
        if kind in ("thm", "opaque")
            checkgroup!(env, kind, decl, mod(assigned[], jobs) + 1 == worker)
            assigned[] += 1
        else
            checkgroup!(env, kind, decl)
        end
        return checked[] += 1
    end
    return checked[]
end

function checkparallel(path, jobs)
    # All workers read the same byte snapshot and own their mutable kernel
    # state. Concurrent writes to the source file cannot split their input.
    data = read(path)
    tasks = map(1:jobs) do worker
        Threads.@spawn try
            onlargestack(() -> checkpartition(data, worker, jobs))
        catch err
            if !(err isa Verdict)
                rethrow()
            end
            err
        end
    end
    results = fetch.(tasks)
    for code in (1, 2), result in results
        if result isa Verdict && result.code == code
            throw(result)
        end
    end
    return only(unique(results))
end
