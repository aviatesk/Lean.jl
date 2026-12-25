@testset "Arena verdict regressions" begin
    for name in ("binder-local-reuse", "binder-local-reuse-deferred", "binder-local-reuse-value", "nat-pow-huge")
        @test verdict(read(joinpath(@__DIR__, "fixtures", "arena-verdicts", name * ".ndjson"), String)) == 1
    end
    for name in ("nat-pow-size", "level-max-imax", "shared-type-nested")
        @test verdict(read(joinpath(@__DIR__, "fixtures", "arena-verdicts", name * ".ndjson"), String)) == 0
    end
end
