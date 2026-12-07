@testset "checking files and open streams" begin
    fixture = joinpath(@__DIR__, "fixtures", "param-tree.ndjson")
    groups = check(fixture)
    @test groups > 0
    @test check(fixture; jobs = 1) == groups
    @test check(fixture) == groups
    @test_throws ArgumentError check(fixture; jobs = 0)
    @test_throws ArgumentError check(fixture; jobs = Threads.nthreads() + 1)
    open(fixture) do io
        @test check(io) == groups
        @test isopen(io)
        @test eof(io)
    end
    @test_throws Verdict check(IOBuffer("invalid export"))
    @test_throws Verdict check(IOBuffer("null"))
    @test_throws Verdict check(IOBuffer(HEADER * "\n[]"))
    if Threads.nthreads() >= 2
        @test check(fixture; jobs = 2) == groups
    end
end
