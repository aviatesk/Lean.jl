using Lean

function verdict(path, root)
    try
        Lean.check(path)
        return 0
    catch err
        if !(err isa Lean.Verdict)
            (println(stderr, "internal error in ", relpath(path, root)); rethrow())
        end
        return err.code
    end
end

# Tally one file: 1 right, 2 declined, 3 wrong; reports the latter two.
function tallyfile(path, root, expected)
    result = verdict(path, root)
    if result == 2
        println("declined ", relpath(path, root))
        return 2
    elseif result == expected
        return 1
    end
    println("wrong verdict ", relpath(path, root))
    return 3
end

function suitearea(root, area, group, expected)
    right = declined = wrong = 0
    for (dir, _, files) in walkdir(joinpath(root, area, group)), file in files
        if !(endswith(file, ".ndjson"))
            continue
        end
        tally = tallyfile(joinpath(dir, file), root, expected)
        right += tally == 1
        declined += tally == 2
        wrong += tally == 3
    end
    println(area, " correct=", right, " declined=", declined)
    return wrong
end

function suite(root, group = "")
    return sum(suitearea(root, area, group, expected) for (area, expected) in (("good", 0), ("bad", 1)))
end

exit(iszero(suite(ARGS...)) ? 0 : 1)
