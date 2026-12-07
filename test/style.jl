using Test

include(joinpath(@__DIR__, "..", "tools", "check_style.jl"))

function style_rules(source)
    return [(v.line, v.rule) for v in StyleCheck.check_source(source, "fixture.jl")]
end
function style_function(n)
    return join(["function f()"; fill("    x = 1", n - 2); "end"], "\n")
end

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
    @test (diagnostic.path == "unicode.jl" && diagnostic.line == 1 && diagnostic.rule == :width)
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
    @test any(v -> v.rule == :parse, malformed)
    @test (all(v -> v.path == "bad.jl", malformed) && all(v -> v.line >= 1, malformed))
    arrow = ["f = x -> begin"; fill("    x", 19); "end"]
    @test any(rule == :length for (_, rule) in style_rules(join(arrow, "\n")))
    closure = ["map(["; fill("    1,", 23); "]) do x"; "    x"; "end"]
    @test isempty(style_rules(join(closure, "\n")))
    overlong = [closure[1:(end - 1)]; fill("    x", 18); last(closure)]
    @test count(==(:length), last.(style_rules(join(overlong, "\n")))) == 1
end

function style_tail_examples()
    function tail(source)
        return [(line, rule) for (line, rule) in style_rules(source) if rule == :tailshortcircuit]
    end
    @test tail("function f(x)\n    y = 1\n    x > 0 && g(y)\nend") == [(3, :tailshortcircuit)]
    @test tail("f = x -> begin\n    x || g(x)\nend") == [(2, :tailshortcircuit)]
    @test tail("f = x -> x && g(x)") == [(1, :tailshortcircuit)]
    @test tail("function f(x)\n    if x\n        1\n    else\n        x || g()\n    end\nend") ==
          [(5, :tailshortcircuit)]
    @test tail("map(xs) do x\n    x && g(x)\nend") == [(2, :tailshortcircuit)]
    @test isempty(tail("function f(x)\n    x || return 0\n    x + 1\nend"))
    @test isempty(tail("f(x) = x && g(x)"))
    @test isempty(tail("function f(x)\n    return x && g(x)\nend"))
    @test isempty(tail("function f(x)\n    y = x && g(x)\n    y\nend"))
end

function style_action_examples()
    function action(source)
        return [rule for (_, rule) in style_rules(source) if rule == :actionshortcircuit]
    end
    flagged = ["return ok || reject(\"x\")", "f(x) = ok || throw(e)", "c && (y = 1)", "c || push!(v, 1)"]
    append!(flagged, ["c && (y += 1)", "c && return 1", "c || Base.error(\"x\")"])
    for source in flagged
        @test action(source) == [:actionshortcircuit]
    end
    for source in ["return a && b", "if a && b\n    1\nend", "f(x) = a || g(y)", "x = a && f(b)", "a && !b"]
        @test isempty(action(source))
    end
end

function style_value_examples()
    function value(source)
        return [rule for (_, rule) in style_rules(source) if rule == :valueshortcircuit]
    end
    flagged = ["while a && b\n    1\nend", "x = a && b ? 1 : 2", "f(x, a || b)", "[a && b, 1]", "g(k = a || b)"]
    append!(flagged, ["[x for x in xs if a && b]", "a && b == c || d ? 1 : 2", "@test a && b"])
    for source in flagged
        @test !isempty(value(source))
    end
    legal = ["a && b", "if a && b\n    1\nend", "x = a && b", "return a || b", "f(x) = a && b"]
    append!(legal, ["while (a && b)\n    1\nend", "(a && b) ? 1 : 2", "g(k = (a || b))"])
    append!(legal, ["f(x, (a || b))", "x = a && b && c", "y = !(a && b)", "@test (a && b)"])
    for source in legal
        @test isempty(value(source))
    end
end

function style_tailif_examples()
    function tailif(source)
        return [(line, rule) for (line, rule) in style_rules(source) if rule == :tailif]
    end
    @test tailif("function f(x)::Bool\n    if x\n        true\n    end\nend") == [(1, :tailif)]
    @test tailif("function f(x)::Bool where T\n    if x\n        1\n    elseif y\n        2\n    end\nend") ==
          [(1, :tailif)]
    @test isempty(tailif("function f(x)::Bool\n    if x\n        true\n    else\n        false\n    end\nend"))
    @test isempty(tailif("function f(x)::Nothing\n    if x\n        g()\n    end\nend"))
    @test isempty(tailif("function f(x)\n    if x\n        g()\n    end\nend"))
    @test isempty(tailif("function f(x)::Bool\n    if x\n        g()\n    end\n    return true\nend"))
    @test isempty(tailif("f(x)::Bool = x"))
end

function style_examples()
    @testset "20–16–120 checker fixtures" begin
        style_length_examples()
        style_whitespace_examples()
        style_syntax_examples()
        style_tail_examples()
        style_action_examples()
        style_value_examples()
        style_tailif_examples()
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
