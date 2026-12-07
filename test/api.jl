@testset "checking files and open streams" begin
    fixture = joinpath(@__DIR__, "fixtures", "param-tree.ndjson")
    groups = check(fixture)
    @test groups > 0
    @test check(fixture) == groups
    open(fixture) do io
        @test check(io) == groups
        @test isopen(io)
        @test eof(io)
    end
    @test_throws Verdict check(IOBuffer("invalid export"))
    @test_throws Verdict check(IOBuffer("null"))
    @test_throws Verdict check(IOBuffer(HEADER * "\n[]"))
end
