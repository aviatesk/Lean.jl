@testset "checking files and open streams" begin
    fixture = joinpath(@__DIR__, "fixtures", "param-tree.ndjson")
    groups = check(fixture)
    @test groups > 0
    @test check(fixture; jobs=1) == groups
    @test check(fixture) == groups
    @test_throws ArgumentError check(fixture; jobs=0)
    @test_throws ArgumentError check(fixture; jobs=Threads.nthreads()+1)
    open(fixture) do io
        @test check(io) == groups
        @test isopen(io)
        @test eof(io)
    end
    @test_throws Verdict check(IOBuffer("invalid export"))
    @test_throws Verdict check(IOBuffer("null"))
    @test_throws Verdict check(IOBuffer(HEADER * "\n[]"))
    if Threads.nthreads() >= 2
        @test check(fixture; jobs=2) == groups
    end
end

@testset "JSON syntax in NDJSON fallback" begin
    readjson = K.readjson
    @test readjson(raw""" { "data": ["a\tb", "\u03b1", "\ud83d\ude80", true, null, -1.25e+2] } """) ==
        Dict("data" => Any["a\tb", "α", "🚀", true, nothing, -125.0])
    @test readjson("9223372036854775808") == big"9223372036854775808"
    @test readjson("[\"\", \"α\", \"\\\\\", \"\\/\"]") == ["", "α", "\\", "/"]
    for invalid in (raw"""["\ud800"]""", raw"""["\udc00"]""", raw"""["\u0xz1"]""",
                    "[01]", "[1e]", "[1,]", "{\"x\":1,\"x\":2}", "{} true", "{")
        @test_throws ArgumentError readjson(invalid)
    end
    @test_throws ArgumentError readjson(String(UInt8[0x22, 0xff, 0x22]))
end
