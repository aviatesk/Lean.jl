using Test

include(joinpath(@__DIR__, "..", "scripts", "check_style.jl"))

style_rules(source) = [(v.line, v.rule) for v in StyleCheck.check_source(source, "fixture.jl")]
style_function(n) = join(["function f()"; fill("    x = 1", n - 2); "end"], "\n")

function style_length_examples()
    @test isempty(style_rules(style_function(20)))
    @test (1, :length) in style_rules(style_function(21))
    body = ["function f()"; fill("    x = 1", 18); ""; "    # comment"; "end"]
    @test isempty(style_rules(join(body, "\n")))
    doc = ["\"\"\""; "Documentation."; "\"\"\""; "function f()"; fill("    x = 1", 15); "end"]
    @test isempty(style_rules(join(doc, "\n")))
    insert!(doc, 5, "    x = 1")
    @test any(rule == :length for (_, rule) in style_rules(join(doc, "\n")))
end

function style_whitespace_examples()
    @test isempty(style_rules(" "^16 * "x = 1\n"))
    @test (1, :indent) in style_rules(" "^17 * "x = 1\n")
    @test isempty(style_rules("\t"^4 * "x = 1\n"))
    @test (1, :indent) in style_rules("\t"^4 * " x = 1\n")
    @test isempty(style_rules("#" * "α"^119 * "\n"))
    @test (1, :width) in style_rules("#" * "α"^120 * "\n")
    @test (1, :width) in style_rules(" "^16 * "#" * "x"^104 * "\n")
    @test isempty(style_rules("#" * "α"^119 * "\r\n"))
    @test (1, :width) in style_rules("\t"^4 * "#" * "x"^104 * "\n")
    diagnostic = only(StyleCheck.check_source("#" * "α"^120, "unicode.jl"))
    @test diagnostic.path == "unicode.jl" && diagnostic.line == 1 && diagnostic.rule == :width
    @test !isempty(diagnostic.message)
end

function style_syntax_examples()
    commented = ["function f()"; fill("    # comment", 25); "    1"; "end"]
    @test isempty(style_rules(join(commented, "\n")))
    quoted = ["function f()"; "    \"\"\""; fill("# text", 18); "\"\"\""; "end"]
    block = ["function f()"; "#="; fill("comment", 25); "=#"; "    1"; "end"]
    @test isempty(style_rules(join(block, "\n")))
    @test any(rule == :length for (_, rule) in style_rules(join(quoted, "\n")))
    short = ["f(x::T)::T where T = begin"; fill("    x", 18); "end"]
    @test isempty(style_rules(join(short, "\n")))
    insert!(short, 2, "    x")
    @test any(rule == :length for (_, rule) in style_rules(join(short, "\n")))
    macrobody = ["macro m()"; fill("    1", 19); "end"]
    @test any(rule == :length for (_, rule) in style_rules(join(macrobody, "\n")))
    wrapped = ["@inline function f()"; fill("    1", 19); "end"]
    @test any(rule == :length for (_, rule) in style_rules(join(wrapped, "\n")))
end

function style_nested_examples()
    inner = ["function outer()"; "    function inner()"; fill("        1", 19); "    end"; "end"]
    rules = style_rules(join(inner, "\n"))
    @test (1, :length) in rules
    @test (2, :length) in rules
    anonymous = ["f = function (x)"; fill("    x", 19); "end"]
    @test any(rule == :length for (_, rule) in style_rules(join(anonymous, "\n")))
    malformed = StyleCheck.check_source("function broken(\n", "bad.jl")
    @test any(v -> v.rule == :parse && v.path == "bad.jl" && v.line >= 1, malformed)
    arrow = ["f = x -> begin"; fill("    x", 19); "end"]
    @test any(rule == :length for (_, rule) in style_rules(join(arrow, "\n")))
    closure = ["map(["; fill("    1,", 23); "]) do x"; "    x"; "end"]
    @test isempty(style_rules(join(closure, "\n")))
    overlong = [closure[1:end-1]; fill("    x", 18); last(closure)]
    @test count(==(:length), last.(style_rules(join(overlong, "\n")))) == 1
end

function style_examples()
    @testset "20–16–120 checker fixtures" begin
        style_length_examples()
        style_whitespace_examples()
        style_syntax_examples()
        style_nested_examples()
    end
end

function style_repository()
    violations = StyleCheck.check_repository(joinpath(@__DIR__, ".."))
    for v in violations
        println(stderr, "$(v.path):$(v.line): $(v.rule): $(v.message)")
    end
    @test isempty(violations)
end

style_examples()
@testset "repository style" begin
    style_repository()
end
