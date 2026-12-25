@testset "literals require valid prelude declarations" begin
    for (label, tag, value) in (("Nat", :natVal, "5"), ("String", :strVal, "abc"))
        x = Export()
        id = name!(x, label)
        ty = esort!(x, lsucc!(x, 0))
        axiom!(x, id, ty)
        @test verdict(x) == 0
        def!(x, name!(x, "invalid"), econst!(x, id), expr!(x, tag, value))
        @test verdict(x) == 1

        missing = Export()
        prop = esort!(missing, 0)
        def!(missing, name!(missing, "unknown"), prop, expr!(missing, tag, value))
        @test verdict(missing) == 2
    end
end

@testset "Arena malformed literal preludes" begin
    root = joinpath(@__DIR__, "fixtures", "bad-prelude")
    cases = filter(file -> endswith(file, "-lit.ndjson"), readdir(root))
    @test length(cases) == 10
    for file in cases
        text = read(joinpath(root, file), String)
        @test verdict(text) == 1
        @test occursin(startswith(file, "nat-") ? "natural literal requires" : "string literal requires", message(text))
    end
end
