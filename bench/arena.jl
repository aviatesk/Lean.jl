using JuliaProject

function suite(root, group="")
    wrong = 0
    for (area,expected) in (("good",0),("bad",1))
        right = declined = 0
        for (dir,_,files) in walkdir(joinpath(root,area,group)), file in files
            endswith(file,".ndjson") || continue
            path = joinpath(dir,file)
            result = try
                open(JuliaProject.check,path)
                0
            catch err
                if !(err isa JuliaProject.Verdict)
                    println(stderr,"internal error in ",relpath(path,root))
                    rethrow()
                end
                err.code
            end
            if result == 2
                declined += 1
                println("declined ",relpath(path,root))
            elseif result == expected
                right += 1
            else
                wrong += 1
                println("wrong verdict ",relpath(path,root))
            end
        end
        println(area," correct=",right," declined=",declined)
    end
    wrong
end

exit(iszero(suite(ARGS...)) ? 0 : 1)
