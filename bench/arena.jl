using Lean

function verdict(path, root)
    try
        Lean.check(path)
        return 0
    catch err
        err isa Lean.Verdict || (println(stderr, "internal error in ", relpath(path, root)); rethrow())
        return err.code
    end
end

function suitearea(root, area, group, expected)
    right = declined = wrong = 0
    for (dir, _, files) in walkdir(joinpath(root, area, group)), file in files
        endswith(file, ".ndjson") || continue
        path = joinpath(dir, file)
        result = verdict(path, root)
        if result == 2
            declined += 1
            println("declined ", relpath(path, root))
        elseif result == expected
            right += 1
        else
            wrong += 1
            println("wrong verdict ", relpath(path, root))
        end
    end
    println(area, " correct=", right, " declined=", declined)
    return wrong
end

function suite(root, group = "")
    sum(suitearea(root, area, group, expected) for (area, expected) in (("good", 0), ("bad", 1)))
end

exit(iszero(suite(ARGS...)) ? 0 : 1)
