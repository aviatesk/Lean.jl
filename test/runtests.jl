using Test, Lean

const K = Lean

include("style.jl")
include("ndjson_fixtures.jl")
include("api.jl")

# The `Verdict` thrown while checking `text`, or `nothing` when it is accepted.
function outcome(text)
    try
        K.check(IOBuffer(text))
        return nothing
    catch err
        err isa K.Verdict || rethrow()
        return err
    end
end
verdict(text) = (v = outcome(text); v === nothing ? 0 : v.code)
verdict(x::Export; kw...) = verdict(exporttext(x; kw...))
message(text) = (v = outcome(text); v === nothing ? "" : v.message)

fixturelines(file) = readlines(joinpath(@__DIR__, "fixtures", file))

@testset "dependent identity" begin
    records = [
        HEADER,
        """{"in":1,"str":{"pre":0,"str":"id"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"bvar":0,"ie":1}""",
        """{"bvar":1,"ie":2}""",
        """{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":3}""",
        """{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":4}""",
        """{"ie":5,"lam":{"binderInfo":"default","body":1,"name":0,"type":1}}""",
        """{"ie":6,"lam":{"binderInfo":"default","body":5,"name":0,"type":0}}""",
        """{"def":{"name":1,"levelParams":[],"type":4,"value":6,"safety":"safe","all":[1]}}"""
    ]
    valid = join(records, "\n")
    @test verdict(valid) == 0
    @test verdict(replace(valid, "\"value\":6" => "\"value\":5")) == 1
    @test verdict(replace(valid, "\"body\":1,\"name\":0" => "\"body\":2,\"name\":0")) == 1
    @test verdict(replace(valid, "\"body\":5" => "\"body\":30")) == 1
    @test verdict(replace(valid, ":" => " : ")) == 0
    @test verdict(replace(valid, "3.1.0" => "4.0.0")) == 2
end

# The generic body type can be the bound local itself or a Pi over it.
function dependentredexcase(returnslocal; wrong = false)
    x = Export()
    p, f, result = (name!(x, label) for label in ("P", "f", "result"))
    prop, ty = esort!(x, 0), esort!(x, lsucc!(x, 0))
    x₀ = ebvar!(x, 0)
    axiom!(x, p, prop)
    axiom!(x, f, epi!(x, ty, x₀))
    body = returnslocal ? eapp!(x, econst!(x, f), x₀) : elam!(x, x₀, x₀)
    applied = eapp!(x, elam!(x, ty, body), returnslocal && wrong ? ty : prop)
    value = returnslocal ? applied : eapp!(x, applied, wrong ? ty : econst!(x, p))
    def!(x, result, prop, value)
    verdict(x)
end

@testset "checked dependent redexes" begin
    for returnslocal in (false, true)
        @test dependentredexcase(returnslocal) == 0
        @test dependentredexcase(returnslocal; wrong = true) == 1
    end
    # (fun A : Type 1 => (fun x : A => x) Prop) Type would type-check
    # only if A were incorrectly specialized before checking the lambda.
    x = Export()
    result = name!(x, "result")
    one = lsucc!(x, 0)
    prop, ty, ty₁ = esort!(x, 0), esort!(x, one), esort!(x, lsucc!(x, one))
    x₀ = ebvar!(x, 0)
    body = eapp!(x, elam!(x, x₀, x₀), prop)
    def!(x, result, ty, eapp!(x, elam!(x, ty₁, body), ty))
    @test verdict(x) == 1
end

# An export with every record kind of the compact layout: names (string and
# numeric components), levels, sorts, constants with universe arguments, binders,
# bound variables and applications.
function layoutuniverses!(x, A, c, c1, c2, c3, u, v, numeric, one, lu, lv, prop, Pc)
    axiom!(x, A, esort!(x, lu); params = [u, v])
    sort1 = esort!(x, one)
    def!(x, c, sort1, econst!(x, A, [one, 0]))
    def!(x, c1, sort1, econst!(x, A, [one, 0]))
    def!(x, c2, prop, econst!(x, A, [0, one]))
    def!(x, c3, esort!(x, lv), econst!(x, A, [lv, lu]); params = [u, v])
    axiom!(x, numeric, Pc)
end

function layoutexport()
    x = Export()
    P, f, h, idf, t, A, c = (name!(x, s) for s in ("P", "f", "h", "idf", "t", "A", "c"))
    c1, c2, c3 = name!(x, "c1"), name!(x, "c2"), name!(x, "c3")
    u, v, numeric = name!(x, "u"), name!(x, "v"), name!(x, 12, A)
    one, lu, lv = lsucc!(x, 0), lparam!(x, u), lparam!(x, v)
    prop = esort!(x, 0)
    axiom!(x, P, prop)
    Pc = econst!(x, P)
    arrow = epi!(x, Pc, Pc)
    axiom!(x, f, arrow)
    axiom!(x, h, Pc)
    def!(x, idf, arrow, elam!(x, Pc, ebvar!(x, 0)))
    thm!(x, t, Pc, eapp!(x, econst!(x, idf), eapp!(x, econst!(x, f), econst!(x, h))))
    layoutuniverses!(x, A, c, c1, c2, c3, u, v, numeric, one, lu, lv, prop, Pc)
    return x
end

@testset "record layouts" begin
    x = layoutexport()
    @test verdict(x) == 0
    for style in (SPACED, REVERSED, Style(pad = " "), Style(colon = " : ")), eol in ("\n", "\r\n")
        @test verdict(x; style, eol) == 0
    end
    @test verdict(x; final = false) == 0
    @test verdict(x; eol = "\r\n", final = false) == 0
    # Universe arguments keep their order: A.{1,0} : Sort 1 but A.{0,1} : Sort 0.
    bad = replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[0,1]")
    @test verdict(bad) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[1]")) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[]")) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[ 1, 0 ]")) == 0
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[ 0, 1 ]")) == 1
end

# Records of a layout other than the canonical one that must not be accepted.
@testset "malformed records" begin
    text = exporttext(layoutexport())
    app = match(r"\{\"app\":\{\"arg\":\d+,\"fn\":\d+\},\"ie\":\d+\}", text).match
    @test verdict(replace(text, app => app * "junk"; count = 1)) == 1
    @test verdict(replace(text, app => app * " true"; count = 1)) == 1
    @test verdict(replace(text, app => app[1:end-1]; count = 1)) == 1
    @test verdict(replace(text, app => replace(app, "\"fn\":" => "\"fn\": "); count = 1)) == 0
    @test verdict(replace(text, app => replace(app, "\"ie\":" => "\"ie\":0"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"fn\":\d+" => "\"fn\":2147483647"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":-1"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":99999999"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":1.0"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":true"); count = 1)) == 1
    @test verdict(replace(text, app => "[]"; count = 1)) == 1
    @test verdict(replace(text, app => "null"; count = 1)) == 1
    @test verdict(replace(text, app => "{}"; count = 1)) == 1
    @test verdict(replace(text, app => "{\"ie\":3,\"ie\":4}"; count = 1)) == 1
    @test verdict(HEADER) == 0
    @test verdict("") == 1
    @test verdict(HEADER * "\n{\"unknown\":{}}") == 2
    @test verdict(replace(text, "\"axiom\":{" => "\"axiom\":{\"isUnsafe\":true,"; count = 1)) == 1
end

@testset "records crossing input blocks" begin
    # A name longer than an input block, with two- and four-byte code points
    # placed at every alignment around the block end.
    function longname(pad, tail)
        x = Export()
        n = name!(x, "a"^pad * tail)
        axiom!(x, n, esort!(x, 0))
        return exporttext(x)
    end
    tail = "αz𝄞y"
    for pad = (2^20-50):(2^20-20)
        text = longname(pad, tail)
        @test verdict(text) == 0
    end
    mktemp() do path, io
        write(io, longname(2^20 - 33, tail))
        close(io)
        @test check(path) == 1
    end
    # The same component spelled with and without escapes is one name, even
    # when the record straddles blocks, so two such axioms clash.
    for pad in (2^20 - 40, 2^20 - 31, 2^20 - 30, 2^20 - 29)
        row(id, spelled) = """{"in":$id,"str":{"pre":0,"str":"$(repeat("a", pad))$spelled"}}"""
        rows = [HEADER, row(1, "α𝄞"), row(2, "\\u03b1\\ud834\\udd1e"), """{"ie":0,"sort":0}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"""]
        @test occursin("duplicate", message(join(rows, "\n")))
        rows[3] = row(2, "\\u03b1\\ud834\\udd1f")
        @test verdict(join(rows, "\n")) == 0
    end
end

@testset "raw UTF-8 name components" begin
    exportname(spelling) = join(
        [HEADER, """{"in":1,"str":{"pre":0,"str":"$spelling"}}""",
            """{"ie":0,"sort":0}""", """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"""], "\n")
    @test verdict(exportname("prefixα𝄞")) == 0
    @test verdict(exportname("prefixα\\ud834\\udd1e")) == 0
    for bytes in ([0x80], [0xc0, 0xaf], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xf0, 0x9d, 0x84])
        @test verdict(exportname("prefixα" * String(bytes))) == 1
    end
    @test verdict(exportname("prefixα\0")) == 1
end

@testset "compact records across input blocks" begin
    x = layoutexport()
    rows = [fixturejson(r) for r in x.rows]
    first = findfirst(startswith("{\"app\""), rows)
    before = sum(ncodeunits, rows[1:first-1]) + first - 1
    function padded(shift)
        pads = copy(rows)
        pads[first-1] = " "^(2^20 - before - shift) * pads[first-1]
        return join([HEADER; pads], "\n") * "\n"
    end
    # Each application record is at the block end for some shift.
    for shift = -8:2:130
        @test verdict(padded(shift)) == 0
    end
    mktemp() do path, io
        write(io, padded(40))
        close(io)
        @test check(path) > 0
    end
end

@testset "sparse export IDs" begin
    records = [
        HEADER,
        """{"in":9,"str":{"pre":0,"str":"P"}}""",
        """{"il":8,"succ":0}""",
        """{"il":1,"succ":8}""",
        """{"ie":300000000,"sort":1}""",
        """{"axiom":{"name":9,"type":300000000,"levelParams":[],"isUnsafe":false}}"""
    ]
    text = join(records, "\n")
    @test verdict(text) == 0
    @test verdict(replace(text, "\"type\":300000000" => "\"type\":2")) == 1
    @test verdict(replace(text, "\"il\":1" => "\"il\":8")) == 1
end

# Dependencies can keep sparse IDs even when every record has compact JSON layout.
function sparsebinders()
    x = Export()
    x.names = 9
    u, p, identity = (name!(x, label) for label in ("u", "P", "id"))
    x.levels = 8
    lu = lparam!(x, u)
    x.exprs = 30
    axiom!(x, p, esort!(x, lu); params = [u])
    x.exprs = 48
    pc = econst!(x, p, [lu])
    x.exprs = 34
    body = ebvar!(x, 0)
    x.exprs = 66
    ty = epi!(x, pc, pc; name = u)
    value = elam!(x, pc, body; name = u)
    def!(x, identity, ty, value; params = [u])
    x
end

@testset "compact sparse binders and constants" begin
    x = sparsebinders()
    text = exporttext(x)
    @test verdict(text) == 0
    @test verdict(x; style = REVERSED) == 0
    @test verdict(x; eol = "\r\n") == 0
    @test verdict(replace(text, "\"us\":[8]" => "\"us\":[7]")) == 1
    @test verdict(replace(text, "\"body\":34" => "\"body\":68")) == 1
    @test verdict(replace(text, "\"name\":9,\"type\":48" => "\"name\":8,\"type\":48")) == 1
    @test verdict(replace(text, "\"ie\":67" => "\"ie\":66")) == 1
end

# Index widths of seven to ten digits in compact application records.
@testset "wide compact indices" begin
    function wide(ids)
        x = Export()
        P, f, h, t = (name!(x, s) for s in ("P", "f", "h", "t"))
        x.exprs = 0
        axiom!(x, P, esort!(x, 0))
        x.exprs = ids[1]
        Pc = econst!(x, P)
        x.exprs = ids[2]
        axiom!(x, f, epi!(x, Pc, Pc))
        axiom!(x, h, Pc)
        x.exprs = ids[3]
        fc = econst!(x, f)
        x.exprs = ids[4]
        hc = econst!(x, h)
        x.exprs = ids[5]
        thm!(x, t, Pc, eapp!(x, fc, hc))
        return x
    end
    @test verdict(wide([12345678, 987654321, 2147483646, 1234567, 123456789])) == 0
    @test verdict(wide([1, 2, 3, 4, 5])) == 0
    @test verdict(wide([12345678, 12345679, 12345680, 12345681, 12345682])) == 0
    @test verdict(wide([99999999, 100000000, 100000001, 999999999, 1000000000])) == 0
    @test verdict(wide([12345678, 987654321, 2147483647, 1234567, 123456789])) == 1
    @test verdict(wide([12345678, 987654321, 12345678, 1234567, 123456789])) == 1
    @test verdict(wide([11, 22, 33, 44, 44])) == 1
    bad = replace(exporttext(wide([11, 22, 33, 44, 55])),
        """{"app":{"arg":44,"fn":33},"ie":55}""" => """{"app":{"arg":56,"fn":33},"ie":55}""")
    @test verdict(bad) == 1
end

@testset "dense decimal ID and terminator matching" begin
    function endoffset(id, digits, ending)
        bytes = Vector{UInt8}(codeunits(" $digits$ending" * "\0"^64))
        GC.@preserve bytes K.predictapp(pointer(bytes), 2, id)
    end
    for id in (1_000_000, 9_999_999, 10_000_000, 99_999_999)
        @test endoffset(id, string(id), "}\n") == 4 + ndigits(id)
        @test endoffset(id, string(id + 1), "}\n") == 0
        @test endoffset(id, "0$id", "}\n") == 0
        @test endoffset(id, string(id), "}\r\n") == 0
    end
end

# Check that both sides of the compact parser's parameter limit keep the last universe.
function theoremcase(n; duplicate = false)
    x = Export()
    p, h, t = (name!(x, label) for label in ("P", "h", "t"))
    params = Int[name!(x, "u$i") for i = 1:n]
    domain = esort!(x, isempty(params) ? 0 : lparam!(x, last(params)))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    duplicate && (params[1] = last(params))
    thm!(x, t, epi!(x, domain, prop), elam!(x, domain, econst!(x, h)); params)
    x
end

@testset "compact and generic theorem parameters" begin
    for style in (CANONICAL, REVERSED)
        for n in (0, 4, 8, 9)
            @test verdict(theoremcase(n); style) == 0
        end
        for n in (8, 9)
            @test verdict(theoremcase(n; duplicate = true); style) == 1
        end
    end
end

# `axiom X.{u,v} : Sort left` and `def Y.{u,v} : Sort right := X.{u,v}` need
# `Sort left` and `Sort right` to be convertible.
function levelcase(levels)
    x = Export()
    un, vn, X, Y = name!(x, "u"), name!(x, "v"), name!(x, "X"), name!(x, "Y")
    u, v = lparam!(x, un), lparam!(x, vn)
    left, right = levels(x, u, v)
    axiom!(x, X, esort!(x, left); params = [un, vn])
    def!(x, Y, esort!(x, right), econst!(x, X, [u, v]); params = [un, vn])
    return verdict(x)
end

@testset "universe level equality" begin
    @test levelcase((x, u, v) -> (limax!(x, u, u), u)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, lsucc!(x, v)), lmax!(x, lsucc!(x, v), u))) == 0
    @test levelcase((x, u, v) -> (lmax!(x, u, v), lmax!(x, v, u))) == 0
    @test levelcase((x, u, v) -> (lmax!(x, u, u), u)) == 0
    @test levelcase((x, u, v) -> (lsucc!(x, lmax!(x, u, v)), lmax!(x, lsucc!(x, u), lsucc!(x, v)))) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, 0), 0)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, v), 0)) == 1
    @test levelcase((x, u, v) -> (limax!(x, 0, u), u)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, lmax!(x, v, lsucc!(x, u))), lmax!(x, u, lmax!(x, v, lsucc!(x, u))))) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, v), lmax!(x, u, v))) == 1
    @test levelcase((x, u, v) -> (lmax!(x, u, v), u)) == 1
    @test levelcase((x, u, v) -> (lsucc!(x, u), u)) == 1
    @test levelcase((x, u, v) -> (u, v)) == 1
    @test levelcase((x, u, v) -> (limax!(x, u, v), v)) == 1
    @test levelcase((x, u, v) -> (lsucc!(x, lmax!(x, u, v)), lmax!(x, lsucc!(x, u), v))) == 1
end

# Two axioms whose names are spelled `first` and `second` (name record bodies).
function twonames(first, second)
    rows = [HEADER, """{"in":1,$first}""", """{"in":2,$second}""", """{"ie":0,"sort":0}"""]
    for id = 1:2
        push!(rows, """{"axiom":{"isUnsafe":false,"levelParams":[],"name":$id,"type":0}}""")
    end
    return join(rows, "\n")
end

@testset "name decoding" begin
    same(a, b) = occursin("duplicate", message(twonames(a, b)))
    @test same("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b1\"}")
    @test same("\"str\":{\"pre\":0,\"str\":\"\"}", "\"str\":{\"str\":\"\",\"pre\":0}")
    @test same("\"str\":{\"pre\":0,\"str\":\"a\\\"b\"}", "\"str\":{\"pre\":0,\"str\":\"a\\u0022b\"}")
    @test same("\"str\":{\"pre\":0,\"str\":\"\\ud83d\\ude80\"}", "\"str\":{\"pre\":0,\"str\":\"🚀\"}")
    @test same("\"num\":{\"i\":12,\"pre\":0}", "\"num\":{ \"pre\":0, \"i\":12 }")
    @test same("\"num\":{\"i\":3000000000,\"pre\":0}", "\"num\":{\"pre\":0,\"i\":3000000000}")
    @test same("\"str\":{\"pre\":0,\"str\":\"a/b\"}", "\"str\":{\"pre\":0,\"str\":\"a\\/b\"}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b2\"}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"12\"}", "\"num\":{\"i\":12,\"pre\":0}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"\"}", "\"str\":{\"pre\":1,\"str\":\"\"}")
    @test !same("\"num\":{\"i\":12,\"pre\":0}", "\"num\":{\"i\":13,\"pre\":0}")
    @test !same("\"num\":{\"i\":3000000000,\"pre\":0}", "\"num\":{\"i\":3000000001,\"pre\":0}")
    @test verdict(twonames("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b2\"}")) == 0
    # The same child of different parents is a different name.
    rows = [HEADER, """{"in":1,"str":{"pre":0,"str":"A"}}""", """{"in":2,"str":{"pre":0,"str":"B"}}""",
        """{"in":3,"str":{"pre":1,"str":"x"}}""", """{"in":4,"str":{"pre":2,"str":"x"}}""", """{"ie":0,"sort":0}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}"""]
    @test verdict(join(rows, "\n")) == 0
    rows[5] = """{"in":4,"str":{"pre":1,"str":"x"}}"""
    @test occursin("duplicate", message(join(rows, "\n")))
end

@testset "JSON syntax in NDJSON fallback" begin
    name(body) = HEADER * "\n" * """{"in":1,"str":{"pre":0,"str":$body}}"""
    @test verdict(name("\"a\\tb\\u03b1\\ud83d\\ude80\\\\\\/\\\"\\b\\f\\n\\r\"")) == 0
    @test verdict(" " * name("\"α\"") * " ") == 0
    @test verdict(HEADER * "\n" * """ { "in" : 1 , "num" : { "i" : 7 , "pre" : 0 } } """) == 0
    for invalid in (raw""""\ud800" """, raw""""\ud800\u0041" """, raw""""\udc00" """, raw""""\u0xz1" """,
        raw""""\u12" """, raw""""\x" """, "\"a\nb\"", "\"unterminated")
        @test verdict(name(invalid)) == 1
    end
    @test verdict(name(String(UInt8[0x22, 0xff, 0x22]))) == 1
    row(body) = HEADER * "\n" * body
    @test verdict(row("""{"in":01,"str":{"pre":0,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":1e,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0.0,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":-1.25e+2,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"num":{"i":9223372036854775808,"pre":0}}""")) == 1
    @test verdict(row("""{"in":1,"num":{"i":-1,"pre":0}}""")) == 1
    @test verdict(row("""{"in":1,"in":2,"str":{"pre":0,"str":"a"}}""")) == 1
    @test occursin("duplicate property", message(row(raw"""{"in":1,"\u0069n":2,"str":{"pre":0,"str":"a"}}""")))
    @test verdict(row(raw"""{"\u0069n":1,"str":{"pre":0,"str":"a"},"é":true}""")) == 0
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"}} true""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"},}""")) == 1
    @test verdict(row("""{"in":1,"str":""")) == 1
    @test verdict(row("{")) == 1
    @test verdict(row("""{"ie":0,"sort":0,"x":[1,]}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"},"x":[1,2]}""")) == 0
end

@testset "JSON numeric ranges and exponent syntax" begin
    identifier(i) = HEADER * "\n" * """{ "in":1, "num":{"pre":0,"i":$i} }"""
    @test verdict(identifier(typemax(Int))) == 0
    @test verdict(identifier(widen(typemax(Int)) + 1)) == 1
    for i in ("-0", "-42", string(typemin(Int)), string(widen(typemin(Int)) - 1))
        @test K.readjson(i) == parse(BigInt, i)
    end
    @test isequal(K.readjson("-0.0"), -0.0)
    @test K.readjson("1E+2") === 100.0
    @test K.readjson("-1.5e-2") === -0.015
    for input in ("-01", "1.", "1e-", "--1")
        @test_throws ArgumentError K.readjson(input)
    end
end

@testset "shared declaration type with different universe parameters" begin
    rows = [HEADER]
    for (i, label) in enumerate(("u", "A", "B"))
        push!(rows, fixturejson((; var"in" = i, str = (; pre = 0, str = label))))
    end
    push!(rows, fixturejson((; il = 1, param = 1)), fixturejson((; ie = 0, sort = 1)))
    ax(name, params) = fixturejson((; axiom = (; name, type = 0, levelParams = params, isUnsafe = false)))
    push!(rows, ax(2, [1]))
    @test verdict(join([rows; ax(3, [1])], "\n")) == 0
    @test verdict(join([rows; ax(3, Int[])], "\n")) == 1
end

@testset "proof irrelevance for function-valued fields" begin
    # P : Prop, F : (P → P) → Prop, h : ∀ f, F f
    # theorem t (f g : P → P) : F g := h f
    records = Any[]
    for (i, label) in enumerate(["P", "F", "h", "t"])
        push!(records, (; var"in" = i, str = (; pre = 0, str = label)))
    end
    add(x) = push!(records, x)
    c(i, n) = add((; ie = i, var"const" = (; name = n, us = Int[])))
    bind(i, tag, dom, body) = add(Dict("ie" => i, tag => (; binderInfo = "default", name = 0, type = dom, body)))
    ax(n, t) = add((; axiom = (; name = n, type = t, levelParams = Int[], isUnsafe = false)))
    add((; il = 1, succ = 0))
    add((; ie = 0, sort = 0))
    add((; ie = 1, sort = 1))
    ax(1, 0)
    c(2, 1)
    bind(3, "forallE", 2, 2)
    bind(4, "forallE", 3, 0)
    ax(2, 4)
    c(5, 2)
    add((; ie = 6, bvar = 0))
    add((; ie = 7, bvar = 1))
    add((; ie = 8, app = (; fn = 5, arg = 6)))
    bind(9, "forallE", 3, 8)
    ax(3, 9)
    c(10, 3)
    add((; ie = 11, app = (; fn = 10, arg = 7)))
    bind(12, "forallE", 3, 9)
    bind(13, "lam", 3, 11)
    bind(14, "lam", 3, 13)
    add((; thm = (; name = 4, type = 12, value = 14, levelParams = Int[], all = [4])))
    exporttext() = join([HEADER; fixturejson.(records)], "\n")
    @test verdict(exporttext()) == 0
    records[8] = (; axiom = (; name = 1, type = 1, levelParams = Int[], isUnsafe = false))
    @test verdict(exporttext()) == 1
end


@testset "deep lambda body obligations" begin
    # f : (P → P) → P. Use the outermost bound variable below 4096 lambdas.
    function nested(bad)
        n = 4096
        rows = Any[]
        for (i, label) in enumerate(("P", "f", "example"))
            push!(rows, (; var"in" = i, str = (; pre = 0, str = label)))
        end
        binder(dom, body) = (; binderInfo = "default", name = 0, type = dom, body)
        ax(name, type) = (; axiom = (; name, type, levelParams = Int[], isUnsafe = false))
        push!(rows, (; ie = 0, sort = 0), ax(1, 0), (; ie = 1, var"const" = (; name = 1, us = Int[])),
            (; ie = 2, forallE = binder(1, 1)), (; ie = 3, forallE = binder(2, 1)), ax(2, 3),
            (; ie = 4, var"const" = (; name = 2, us = Int[])), (; ie = 5, bvar = n - 1))
        body = bad ? 0 : 5
        for i = 1:n
            lam = 4 + 2i
            push!(rows, (; ie = lam, lam = binder(1, body)), (; ie = lam + 1, app = (; fn = 4, arg = lam)))
            body = lam + 1
        end
        push!(rows, (; thm = (; name = 3, type = 1, value = body, levelParams = Int[], all = [3])))
        join([HEADER; fixturejson.(rows)], "\n")
    end
    @test verdict(nested(false)) == 0
    @test verdict(nested(true)) == 1
end

@testset "deep application checks its innermost argument" begin
    # P : Prop, f : P → P, h : P. Build f (f (... h)) with 8000 nodes.
    function chainprefix()
        rows = String[HEADER]
        for (i, s) in enumerate(("P", "f", "h", "result"))
            push!(rows, fixturejson((; var"in" = i, str = (; pre = 0, str = s))))
        end
        add(row) = push!(rows, fixturejson(row))
        axiom(name, type) = add((; axiom = (; name, type, levelParams = Int[], isUnsafe = false)))
        constant(ie, name) = add((; ie, var"const" = (; name, us = Int[])))
        add((; ie = 0, sort = 0))
        axiom(1, 0)
        constant(1, 1)
        add((; ie = 2, forallE = (; binderInfo = "default", name = 0, type = 1, body = 1)))
        axiom(2, 2)
        constant(3, 2)
        axiom(3, 1)
        constant(4, 3)
        return rows
    end
    function chain(leaf)
        rows = chainprefix()
        add(row) = push!(rows, fixturejson(row))
        arg = leaf
        for ie = 5:8004
            add((; ie, app = (; fn = 3, arg)))
            arg = ie
        end
        add((; thm = (; name = 4, type = 1, value = arg, levelParams = Int[], all = [4])))
        join(rows, "\n")
    end
    @test verdict(chain(4)) == 0
    @test verdict(chain(1)) == 1
end


# Even an argument erased from the codomain must be in scope and have the right type.
function checkdeepbound(index)
    x = Export()
    p, q, f, h = (name!(x, label) for label in ("P", "Q", "f", "h"))
    prop = esort!(x, 0)
    axiom!(x, p, prop)
    axiom!(x, q, prop)
    pc, qc = econst!(x, p), econst!(x, q)
    axiom!(x, f, epi!(x, pc, pc))
    ty, value = pc, eapp!(x, econst!(x, f), ebvar!(x, index))
    for depth = 1:70
        dom = depth == 70 ? pc : qc
        ty, value = epi!(x, dom, ty), elam!(x, dom, value)
    end
    thm!(x, h, ty, value)
    verdict(x)
end

@testset "checked bound application arguments" begin
    @test checkdeepbound(69) == 0
    @test checkdeepbound(0) == 1
    @test checkdeepbound(70) == 1
end

# Names of the checked Init declarations in `nat-add-ble.ndjson`.
function natnames(lines)
    rows = lines[2:end]
    return (; nat = nameid(rows, "Nat"), zero = nameid(rows, "Nat", "zero"), succ = nameid(rows, "Nat", "succ"),
        add = nameid(rows, "Nat", "add"), ble = nameid(rows, "Nat", "ble"), bool = nameid(rows, "Bool"),
        btrue = nameid(rows, "Bool", "true"), bfalse = nameid(rows, "Bool", "false"))
end

# Replace the definition of declaration `id` by one built from `build(export)`,
# which adds the expressions it needs and returns the new definition row.
function replacedef(lines, id, build)
    i = findrow(lines, "{\"def\":{\"all\":[$id]")
    y = Export(lines)
    row = build(y, parse(Int, match(r"\"type\":(\d+)", lines[i])[1]))
    rendered = [r isa AbstractString ? r : fixturejson(r) for r in y.rows[length(lines):end]]
    return [lines[1:i-1]; rendered; fixturejson(row); lines[i+1:end]]
end
function fakedef(y, id, type, value)
    return (; def = (; all = [id], hints = "abbrev", levelParams = Int[], name = id, safety = "safe", type, value))
end

const NATLINES = fixturelines("nat-add-ble.ndjson")
const NAT = natnames(NATLINES)

# `fun _ _ => first` and `fun _ _ => Bool.true`, bodies different from the
# structural recursion of `Nat.add` and `Nat.ble`.
fakeadd(y, type) = fakedef(y, NAT.add, type, elam!(y, econst!(y, NAT.nat), elam!(y, econst!(y, NAT.nat), ebvar!(y, 1))))
function fakeble(y, type)
    nat = econst!(y, NAT.nat)
    return fakedef(y, NAT.ble, type, elam!(y, nat, elam!(y, nat, econst!(y, NAT.btrue))))
end
const FAKEADD = replacedef(NATLINES, NAT.add, fakeadd)
const FAKEBLE = replacedef(NATLINES, NAT.ble, fakeble)

# Expression builders: functions of the export and the names of the Nat library.
natlit(n) = (x, i) -> enat!(x, n)
plus(a, b) = (x, i) -> eapp!(x, econst!(x, i.add), a(x, i), b(x, i))
leq(a, b) = (x, i) -> eapp!(x, econst!(x, i.ble), a(x, i), b(x, i))
succ(a) = (x, i) -> eapp!(x, econst!(x, i.succ), a(x, i))
zero() = (x, i) -> econst!(x, i.zero)
symbol(s) = (x, i) -> i[s]
boolean(b) = (x, i) -> econst!(x, b ? i.btrue : i.bfalse)

# An export extending `lines` with `P : D → Prop`, `h : P left` and
# `thm t : P right := h`, where D is Nat or Bool. It also provides the Nat
# constants x and y. `setup(export, names)` may add more declarations.
function conversion(lines, domain, left, right; setup = (x, i) -> (;))
    x = Export(lines)
    names = merge(natnames(lines), (;))
    nat = econst!(x, names.nat)
    vx, vy = name!(x, "x"), name!(x, "y")
    axiom!(x, vx, nat)
    axiom!(x, vy, nat)
    ids = merge(names, (; x = econst!(x, vx), y = econst!(x, vy)))
    ids = merge(ids, setup(x, ids))
    P, h, t = name!(x, "P"), name!(x, "h"), name!(x, "t")
    dom = domain == :nat ? nat : econst!(x, names.bool)
    axiom!(x, P, epi!(x, dom, esort!(x, 0)))
    Pc = econst!(x, P)
    axiom!(x, h, eapp!(x, Pc, left(x, ids)))
    thm!(x, t, eapp!(x, Pc, right(x, ids)), econst!(x, h))
    return x
end
equal(lines, a, b; domain = :nat, kw...) = verdict(conversion(lines, domain, a, b; kw...))

@testset "natural-number arithmetic" begin
    @test verdict(exporttext(Export(NATLINES))) == 0
    @test verdict(exporttext(Export(FAKEADD))) == 0
    @test verdict(exporttext(Export(FAKEBLE))) == 0
    eq(a, b; kw...) = equal(NATLINES, a, b; kw...)
    @test eq(natlit(5), plus(natlit(2), natlit(3))) == 0
    @test eq(natlit(6), plus(natlit(2), natlit(3))) == 1
    @test eq(natlit(0), zero()) == 0
    @test eq(natlit(5), succ(natlit(4))) == 0
    @test eq(succ(natlit(4)), natlit(6)) == 1
    @test eq(natlit(1), succ(zero())) == 0
    # Exact arithmetic at the machine-word boundary.
    word = typemax(UInt64)
    @test eq(natlit(big(2)^64), plus(natlit(word), natlit(1))) == 0
    @test eq(natlit(big(2)^64 - 1), plus(natlit(word), natlit(1))) == 1
    @test eq(natlit(big(2)^65 - 2), plus(natlit(word), natlit(word))) == 0
    @test eq(natlit(big(2)^128), plus(natlit(big(2)^127), natlit(big(2)^127))) == 0
    @test eq(natlit(word), plus(natlit(word - 1), natlit(1))) == 0
    @test eq(boolean(false), leq(natlit(big(2)^64), natlit(word)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(word), natlit(big(2)^64)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(big(2)^64), natlit(word)); domain = :bool) == 1
    # Comparisons.
    @test eq(boolean(true), leq(natlit(3), natlit(100)); domain = :bool) == 0
    @test eq(boolean(false), leq(natlit(100), natlit(3)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(100), natlit(3)); domain = :bool) == 1
    @test eq(boolean(true), leq(natlit(3), natlit(3)); domain = :bool) == 0
    # A deep closed sum is evaluated without recursion limits.
    function chain(n, start = natlit(1))
        (x, i) -> foldl((acc, _) -> eapp!(x, econst!(x, i.add), acc, enat!(x, 1)), 1:n; init = start(x, i))
    end
    @test eq(natlit(2049), chain(2048)) == 0
    @test eq(natlit(2050), chain(2048)) == 1
    @test eq(natlit(2048 + 7), chain(2048, plus(natlit(3), natlit(4)))) == 0
end

@testset "natural-number offsets over a symbolic base" begin
    eq(a, b; kw...) = equal(NATLINES, a, b; kw...)
    x, y = symbol(:x), symbol(:y)
    @test eq(plus(plus(x, natlit(1)), natlit(2)), plus(x, natlit(3))) == 0
    @test eq(plus(plus(x, natlit(1)), natlit(2)), plus(x, natlit(4))) == 1
    @test eq(plus(x, natlit(1)), plus(y, natlit(1))) == 1
    @test eq(plus(x, natlit(4097)), plus(x, natlit(4097))) == 0
    @test eq(plus(x, natlit(4097)), plus(x, natlit(4098))) == 1
    @test eq(succ(plus(x, natlit(2047))), plus(x, natlit(2048))) == 0
    @test eq(succ(plus(x, natlit(2047))), plus(x, natlit(2049))) == 1
    @test eq(plus(x, natlit(0)), x) == 0
    @test eq(plus(natlit(0), x), x) == 1
    # Successors cancel in comparisons against literals.
    big32 = natlit(2^32)
    cancelled(k) = leq(natlit(2^32 - k), x)
    @test eq(leq(big32, plus(x, natlit(2048))), cancelled(2048); domain = :bool) == 0
    @test eq(leq(plus(x, natlit(2048)), natlit(2048)), leq(x, natlit(0)); domain = :bool) == 0
    @test eq(leq(plus(x, natlit(2048)), natlit(2048)), leq(x, natlit(1)); domain = :bool) == 1
    @test eq(leq(natlit(10), plus(x, natlit(20))), boolean(true); domain = :bool) == 0
    @test eq(leq(natlit(10), plus(x, natlit(20))), boolean(false); domain = :bool) == 1
    # Forward and backward comparison order is kept.
    @test eq(leq(plus(x, natlit(5)), natlit(4096)), leq(x, natlit(4091)); domain = :bool) == 0
    @test eq(leq(natlit(4096), plus(x, natlit(5))), leq(natlit(4091), x); domain = :bool) == 0
    @test eq(leq(natlit(4096), plus(x, natlit(5))), leq(x, natlit(4091)); domain = :bool) == 1
end

@testset "primitive arithmetic needs the checked definition" begin
    # Exported definitions of Nat.add and Nat.ble that do not satisfy the
    # defining equations compute as written, not as the primitive operations.
    @test equal(FAKEADD, natlit(1), plus(natlit(1), natlit(2))) == 0
    @test equal(FAKEADD, natlit(3), plus(natlit(1), natlit(2))) == 1
    @test equal(FAKEADD, symbol(:x), plus(symbol(:x), symbol(:y))) == 0
    @test equal(FAKEADD, natlit(0), plus(natlit(0), natlit(5))) == 0
    @test equal(FAKEADD, natlit(5), plus(natlit(0), natlit(5))) == 1
    @test equal(FAKEBLE, boolean(true), leq(natlit(5), natlit(3)); domain = :bool) == 0
    @test equal(FAKEBLE, boolean(false), leq(natlit(5), natlit(3)); domain = :bool) == 1
    @test equal(FAKEBLE, boolean(true), leq(symbol(:x), symbol(:y)); domain = :bool) == 0
    @test equal(NATLINES, boolean(false), leq(natlit(5), natlit(3)); domain = :bool) == 0
    # Deep chains through the same definitions.
    chain(n) = (x, i) -> foldl((acc, _) -> eapp!(x, econst!(x, i.add), acc, enat!(x, 1)), 1:n; init = enat!(x, 1))
    @test equal(FAKEADD, natlit(1), chain(300)) == 0
    @test equal(FAKEADD, natlit(301), chain(300)) == 1
end

# Lambdas over `n` natural numbers returning the one bound at index `k`,
# applied to 1, 2, ..., n.
function selecting(n, k)
    (x, i) -> begin
        body = ebvar!(x, k)
        nat = econst!(x, i.nat)
        for _ = 1:n
            body = elam!(x, nat, body)
        end
        foldl((f, a) -> eapp!(x, f, enat!(x, a)), 1:n; init = body)
    end
end

@testset "bound variables beyond the capture mask" begin
    for n in (70, 160), k in (0, 1, 62, 63, 64, 65, n - 1)
        @test equal(NATLINES, natlit(n - k), selecting(n, k)) == 0
        @test equal(NATLINES, natlit(n - k + 1), selecting(n, k)) == 1
    end
end

# `g : Nat → ... → Nat` with n arguments; `g 1 ... n` built twice, the second
# time with the argument at `position` replaced by `other`.
function wide(n, position, other)
    setup(x, i) = begin
        nat, g = i.nat, name!(x, "g")
        type = foldl((body, _) -> epi!(x, econst!(x, nat), body), 1:n; init = econst!(x, nat))
        axiom!(x, g, type)
        (; g = econst!(x, g))
    end
    spine(skip) = (x, i) -> foldl((f, a) -> eapp!(x, f, enat!(x, a == skip ? other : a)), 1:n; init = i.g)
    return equal(NATLINES, spine(0), spine(position); setup)
end

@testset "wide application spines" begin
    for n in (1, 2, 32, 33, 1024)
        @test wide(n, 0, 0) == 0
        @test wide(n, 1, 7777) == 1
        @test wide(n, n, 7777) == 1
        @test wide(n, (n + 1) ÷ 2, 7777) == 1
    end
end

# The same open lambda is reused under different binders. Its free variable
# must be read from the correct environment on every use.
function capturetheorems!(x, Pc, Rc, h, t, ac, bc, wrong)
    # (λ x => λ y => x) a b and (λ y => λ x => y) b a.
    shared = elam!(x, Pc, ebvar!(x, 1))
    outer = elam!(x, Pc, shared)
    first = eapp!(x, outer, ac, bc)
    second = eapp!(x, outer, bc, ac)
    htype = eapp!(x, Rc, first)
    value = econst!(x, h)
    aux = name!(x, "aux")
    thm!(x, aux, htype, value)
    thm!(x, t, eapp!(x, Rc, wrong ? second : first), econst!(x, aux))
end

function capturecase(wrong)
    x = Export()
    P, a, b, R, h, t = (name!(x, s) for s in ("P", "a", "b", "R", "h", "t"))
    one = lsucc!(x, 0)
    prop = esort!(x, 0)
    type = esort!(x, one)
    axiom!(x, P, type)
    Pc = econst!(x, P)
    axiom!(x, a, Pc)
    axiom!(x, b, Pc)
    ac, bc = econst!(x, a), econst!(x, b)
    axiom!(x, R, epi!(x, Pc, prop))
    Rc = econst!(x, R)
    axiom!(x, h, eapp!(x, Rc, ac))
    capturetheorems!(x, Pc, Rc, h, t, ac, bc, wrong)
    return x
end

@testset "open expressions under distinct binders" begin
    @test verdict(capturecase(false)) == 0
    @test verdict(capturecase(true)) == 1
end

# A closed Pi is used at two universe substitutions in the same declaration.
function substitutioncase(wrong)
    x = Export()
    u, W, T, a, b = (name!(x, s) for s in ("u", "W", "T", "a", "b"))
    lu, one = lparam!(x, u), lsucc!(x, 0)
    su, s0, s1 = esort!(x, lu), esort!(x, 0), esort!(x, one)
    # W.{u} : Sort (u+1) := (Sort u -> Sort u)
    wtype = esort!(x, lsucc!(x, lu))
    wbody = epi!(x, su, su)
    def!(x, W, wtype, wbody; params = [u])
    # A W instance occurs as both a domain and the type of an identity.
    w0, w1 = econst!(x, W, [0]), econst!(x, W, [one])
    def!(x, a, w0, elam!(x, s0, ebvar!(x, 0)))
    def!(x, b, w1, elam!(x, wrong ? s0 : s1, ebvar!(x, 0)))
    # A further declaration makes the two instances occur together.
    axiom!(x, T, epi!(x, w0, epi!(x, w1, s0)))
    return x
end

@testset "closed Pi under different universe substitutions" begin
    @test verdict(substitutioncase(false)) == 0
    @test verdict(substitutioncase(true)) == 1
end

# Check nested and mutual recursor metadata on real exports. The mutation is
# confined to the first occurrence of `field` within the selected section.
function tamperfield(row, section, field, delta)
    start = findfirst("\"$section\":[", row)
    start === nothing && error("missing $section")
    r = findnext(Regex("\\\"$field\\\":(\\d+)"), row, last(start))
    r === nothing && error("missing $field")
    old = row[r]
    n = parse(Int, split(old, ':')[2])
    return row[1:first(r)-1] * "\"$field\":$(n + delta)" * row[last(r)+1:end]
end

@testset "parameterized nested recursors" begin
    rows = fixturelines("param-tree.ndjson")
    @test verdict(join(rows, "\n")) == 0
    i = only(findall(r -> startswith(r, "{\"inductive\":") && occursin("\"numNested\":1", r), rows))
    rows[i] = tamperfield(rows[i], "recs", "numParams", -1)
    @test verdict(join(rows, "\n")) == 1
end

@testset "inductive index telescope behind a definition" begin
    rows = fixturelines("indexed-alias.ndjson")
    @test verdict(join(rows, "\n")) == 0
    i = only(findall(startswith("{\"inductive\":"), rows))
    rows[i] = tamperfield(rows[i], "types", "numIndices", 1)
    @test verdict(join(rows, "\n")) == 1
end

@testset "mutual recursors with nested containers and indices" begin
    rows = fixturelines("mutual-tree.ndjson")
    @test verdict(join(rows, "\n")) == 0
    groups = findall(r -> startswith(r, "{\"inductive\":") && occursin(r"\"types\":\[\{[^}]*\},\{", r), rows)
    @test length(groups) == 2
    for i in groups
        bad = copy(rows)
        bad[i] = tamperfield(rows[i], "recs", "numMotives", -1)
        @test verdict(join(bad, "\n")) == 1
    end
end

@testset "list definitions and recursors" begin
    lines = fixturelines("list-rules.ndjson")
    @test verdict(join(lines, "\n")) == 0
    # Renaming unrelated checked bodies to primitive-like names must not make
    # them behave differently; no name alone certifies a reduction rule.
    renamed = replace(join(lines, "\n"), "kernelTestEmpty" => "map", "kernelTestInit" => "foldr")
    @test verdict(renamed) == 0
end

@testset "parallel workers verify theorem bodies" begin
    x = Export()
    P, p, a, b = (name!(x, s) for s in ("P", "p", "a", "b"))
    axiom!(x, P, esort!(x, 0))
    Pc = econst!(x, P)
    axiom!(x, p, Pc)
    thm!(x, a, Pc, econst!(x, p))
    thm!(x, b, Pc, econst!(x, a))
    good = exporttext(x)
    bad = replace(good, "\"value\":$(x.exprs-1)" => "\"value\":$Pc"; count = 1)
    @test good != bad
    @test verdict(good) == 0
    @test verdict(bad) == 1
    # Pkg.test is normally single-threaded; exercise the public parallel API
    # in a fresh process with two threads rather than silently skipping it.
    mktemp() do path, io
        write(io, good)
        flush(io)
        script = "using Lean; @assert Lean.check(ARGS[1]; jobs=2) == 4"
        cmd = `$(Base.julia_cmd()) --startup-file=no --threads=2 --project=$(dirname(@__DIR__)) -e $script $path`
        @test success(cmd)
        seekstart(io)
        truncate(io, 0)
        write(io, bad)
        flush(io)
        script =
            "using Lean; try Lean.check(ARGS[1]; jobs=2); exit(3); " *
            "catch e; exit(e isa Lean.Verdict ? e.code-1 : 4); end"
        cmd = `$(Base.julia_cmd()) --startup-file=no --threads=2 --project=$(dirname(@__DIR__)) -e $script $path`
        @test success(cmd)
    end
end

# List indexing must use the checked implementation, including the fallback.
function listindexcase(operation, index, expected)
    lines = fixturelines("list-rules.ndjson")
    names = lines[2:end]
    x = Export(lines)
    Nat = econst!(x, nameid(names, "Nat"))
    nil = eapp!(x, econst!(x, nameid(names, "List", "nil"), [0]), Nat)
    cons = econst!(x, nameid(names, "List", "cons"), [0])
    xs = eapp!(x, cons, Nat, enat!(x, 4), eapp!(x, cons, Nat, enat!(x, 9), nil))
    f = econst!(x, nameid(names, "List", operation), [0])
    result = eapp!(x, f, Nat, enat!(x, 17), xs, enat!(x, index))
    P, h, t = name!(x, "P"), name!(x, "h"), name!(x, "t")
    axiom!(x, P, epi!(x, Nat, esort!(x, 0)))
    Pc = econst!(x, P)
    axiom!(x, h, eapp!(x, Pc, enat!(x, expected)))
    thm!(x, t, eapp!(x, Pc, result), econst!(x, h))
    return verdict(x)
end

@testset "list indexing follows the checked body" begin
    @test listindexcase("kernelTestIndex", 0, 4) == 0
    @test listindexcase("kernelTestIndex", 1, 9) == 0
    @test listindexcase("kernelTestIndex", 3, 17) == 0
    @test listindexcase("kernelTestIndex", 1, 17) == 1
    @test listindexcase("kernelTestDefault", 0, 17) == 0
    @test listindexcase("kernelTestDefault", 0, 4) == 1
end

# Fingerprints cover transitive dependencies, not just their names.
function dependentfingerprint(dependency)
    x = Export()
    A, B = name!(x, "A"), name!(x, "B")
    one = lsucc!(x, 0)
    p, q = esort!(x, 0), esort!(x, one)
    axiom!(x, A, dependency == 0 ? p : q)
    axiom!(x, B, econst!(x, A))
    hashes = String[]
    K.readexport(IOBuffer(exporttext(x))) do e, kind, d
        K.checkdecl!(e, kind, d)
        ids = K.groupnames(e, kind, d)
        hash = K.fingerprint(e, kind, d, ids)
        e.fingerprints[only(ids)] = hash
        push!(hashes, hash)
    end
    return last(hashes)
end

@testset "arithmetic fingerprints include dependencies" begin
    @test dependentfingerprint(0) != dependentfingerprint(1)
end

# These compact exports encode past soundness failures. Fixtures are not part of the explicit precompile workload.
@testset "proofs, projections, recursors and cache contexts" begin
    good = ("104_proofIrrelevance", "106_proofIrrelevanceWhnf", "107_proofIrrelevanceUnderBinder",
        "098_projRed", "discarded-argument-match")
    bad = ("105_proofIrrelevanceBad", "056_reduceCtorType.mk", "proj-of-param-prop",
        "eta-ctor-alias", "rec-rule-wrong-arg", "open-term-cache-context")
    for name in good
        @test verdict(read(joinpath(@__DIR__, "fixtures", "regression-$name.ndjson"), String)) == 0
    end
    for name in bad
        @test verdict(read(joinpath(@__DIR__, "fixtures", "regression-$name.ndjson"), String)) == 1
    end
end

# Lean 4.36.0: leanexport Init -- Int.add Int.sub Int.neg Int.mul
# This is the dependency-closed export of Lean's Init arithmetic definitions.
# Compare two explicitly constructed values of Int in a dependent type.
function integercase(op, a, b, expected)
    lines = fixturelines("integer-primitives.ndjson")
    names = lines[2:end]
    x = Export(lines)
    int = econst!(x, nameid(names, "Int"))
    ctor(n) = eapp!(x, econst!(x, nameid(names, "Int", n < 0 ? "negSucc" : "ofNat")),
        enat!(x, n < 0 ? -n - 1 : n))
    fn = econst!(x, nameid(names, "Int", op))
    result = op == "neg" ? eapp!(x, fn, ctor(a)) : eapp!(x, fn, ctor(a), ctor(b))
    P, h, t = name!(x, "integerTestP"), name!(x, "integerTestH"), name!(x, "integerTestT")
    axiom!(x, P, epi!(x, int, esort!(x, 0)))
    pc = econst!(x, P)
    axiom!(x, h, eapp!(x, pc, ctor(expected)))
    thm!(x, t, eapp!(x, pc, result), econst!(x, h))
    return verdict(x)
end

@testset "signed constructor arithmetic" begin
    @test integercase("add", -7, 7, 0) == 0
    @test integercase("sub", 1, 7, -6) == 0
    @test integercase("neg", -7, 0, 7) == 0
    @test integercase("mul", -7, -3, 21) == 0
    @test integercase("mul", -7, 3, -21) == 0
    @test integercase("add", -7, 7, 1) == 1
end

# Compare pairs, or fields projected from pairs, in a dependent proposition.
function pairexport(left, right; projected = false)
    lines = fixturelines("mutual-tree.ndjson")
    names = lines[2:end]
    x = Export(lines)
    nat = econst!(x, nameid(names, "Nat"))
    prodname = nameid(names, "Prod")
    prod = eapp!(x, econst!(x, prodname, [0, 0]), nat, nat)
    mk = econst!(x, nameid(names, "Prod", "mk"), [0, 0])
    pair(v) = eapp!(x, mk, nat, nat, enat!(x, v[1]), enat!(x, v[2]))
    select(v) = projected ? eproj!(x, prodname, pair(v), 0) : pair(v)
    P, h, t = name!(x, "pairTestP"), name!(x, "pairTestH"), name!(x, "pairTestT")
    axiom!(x, P, epi!(x, projected ? nat : prod, esort!(x, 0)))
    pc = econst!(x, P)
    axiom!(x, h, eapp!(x, pc, select(left)))
    thm!(x, t, eapp!(x, pc, select(right)), econst!(x, h))
    return x
end
paircase(left, right; projected = false) = verdict(pairexport(left, right; projected))

@testset "constructor data fields and projections" begin
    @test paircase((4, 9), (4, 9)) == 0
    @test paircase((4, 9), (5, 9)) == 1
    @test paircase((4, 9), (4, 8)) == 1
    @test paircase((4, 9), (4, 8); projected = true) == 0
    @test paircase((4, 9), (5, 9); projected = true) == 1
end

@testset "projection through a reducible constructor telescope" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    box, ctor, alias = Int32[2, 3, 4]
    boxnode = node(K.Node(K.ConstTerm, box, 1))
    refalias = node(K.Node(K.ConstTerm, alias, 1))
    firstfield = node(K.Node(K.Bound, 0))
    pi(a, b) = node(K.Node(K.Pi, a, b))
    ty = pi(type, pi(firstfield, boxnode))
    e.declarations[box] = K.Declaration(e.paramsid, type, 0)
    e.declarations[alias] = K.Declaration(e.paramsid, type, ty, 1)
    e.declarations[ctor] = K.Declaration(e.paramsid, refalias, 0)
    e.structures[box] = K.StructInfo(ctor, 0, 2, false, false, false)
    family = K.mkconst(e, box, Int32[])
    major = K.mkvar(e, 0, family)
    @test K.issort(e, K.projtype(e, box, Int32(0), major))
    t = K.projtype(e, box, Int32(1), major)
    @test K.isproj(e, t) && K.projsource(e, t) == major && K.projindex(e, t) == 0
end

# Generated from DeepProjection.lean and DeepProjectionProof.lean with
# Lean 4.36.0: leanexport DeepProjectionProof -- deepProjectionTest.
@testset "deep independent proposition projection" begin
    path = joinpath(@__DIR__, "fixtures", "regression-deep-projection.ndjson")
    @test verdict(read(path, String)) == 0
end

@testset "projection past data and deep binders" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 100000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    pi(a, b) = node(K.Node(K.Pi, a, b))
    bound(i) = node(K.Node(K.Bound, i))
    box, ctor = Int32[2, 3]
    family = node(K.Node(K.ConstTerm, box, 1))
    deep = bound(66)
    for _ = 1:65
        deep = pi(prop, deep)
    end
    # The proof field reads P but not the preceding data field X.
    body = pi(deep, node(K.Node(K.App, family, bound(2))))
    e.declarations[box] = K.Declaration(e.paramsid, pi(prop, prop), 0)
    e.declarations[ctor] = K.Declaration(e.paramsid, pi(prop, pi(type, body)), 0)
    e.structures[box] = K.StructInfo(ctor, 1, 2, false, false, false)
    param = K.mkvar(e, 0, K.mksort(e, K.ZERO))
    ty = K.applyval(e, K.mkconst(e, box, K.NOLEVELS), param)
    field = K.projtype(e, box, Int32(1), K.mkvar(e, 1, ty))
    @test K.isbinder(e, field) && K.valuesort(e, field) == K.ZERO
    # A proof field that actually depends on X may not be projected past it.
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 100000
    prop = node(K.Node(K.SortTerm, K.ZERO))
    type = node(K.Node(K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO)))
    family = node(K.Node(K.ConstTerm, box, 1))
    predicate = pi(type, prop)
    dependent = node(K.Node(K.App, bound(1), bound(0)))
    body = pi(dependent, node(K.Node(K.App, family, bound(2))))
    e.declarations[box] = K.Declaration(e.paramsid, pi(predicate, prop), 0)
    e.declarations[ctor] = K.Declaration(e.paramsid, pi(predicate, pi(type, body)), 0)
    e.structures[box] = K.StructInfo(ctor, 1, 2, false, false, false)
    predty = K.evaluate(e, predicate, K.EMPTY, K.IDSUB)
    ty = K.applyval(e, K.mkconst(e, box, K.NOLEVELS), K.mkvar(e, 0, predty))
    @test_throws K.Verdict K.projtype(e, box, Int32(1), K.mkvar(e, 1, ty))
end

@testset "failed argument probes do not taint conversion" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    arrow = node(K.Node(K.Pi, prop, type))
    # The body reads its argument but reduces to a constant, so arguments differ yet the applications agree.
    ignored = node(K.Node(K.Lam, prop, prop))
    body = node(K.Node(K.Lam, prop, node(K.Node(K.App, ignored, node(K.Node(K.Bound, 0))))))
    id = Int32(2)
    e.declarations[id] = K.Declaration(e.paramsid, arrow, body, 1)
    f = K.mkconst(e, id, Int32[])
    dom = K.mksort(e, K.ZERO)
    a, b = K.mkvar(e, 0, dom), K.mkvar(e, 1, dom)
    left, right = K.applyval(e, f, a), K.applyval(e, f, b)
    @test !K.probeargs(e, left, right)
    @test K.defeq(e, left, right)
    @test K.defeq(e, right, left)
    @test e.probefuel == -1
end

# A proof argument is skipped for its type alone, so every argument its domain reads must be compared too.
function skipenv()
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    return e
end
function addnode!(e, tag, a, b = 0)
    K.addnode!(e, length(e.nodes), K.Node(tag, a, b))
    return Int32(length(e.nodes))
end
function applyall(e, head, args...)
    for arg in args
        head = K.applyval(e, head, arg)
    end
    return head
end

@testset "a skipped proof argument keeps the arguments its type reads" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    bound(i) = addnode!(e, K.Bound, i)
    # def f (p : Prop) (h : p) : p := h
    ty = addnode!(e, K.Pi, prop, addnode!(e, K.Pi, bound(0), bound(1)))
    body = addnode!(e, K.Lam, prop, addnode!(e, K.Lam, bound(0), bound(0)))
    e.declarations[Int32(2)] = K.Declaration(e.paramsid, ty, body, 1)
    f = K.mkconst(e, Int32(2), Int32[])
    sort = K.mksort(e, K.ZERO)
    P, Q = K.mkvar(e, 0, sort), K.mkvar(e, 1, sort)
    hP, hP2, hQ = K.mkvar(e, 2, P), K.mkvar(e, 3, P), K.mkvar(e, 4, Q)
    left = applyall(e, f, P, hP)
    @test K.irrelevantargs(e, left) == 0b10
    @test !K.argseq(e, left, applyall(e, f, Q, hQ))
    @test !K.defeq(e, left, applyall(e, f, Q, hQ))
    @test K.argseq(e, left, applyall(e, f, P, hP2))
    @test K.defeq(e, left, applyall(e, f, P, hP2))
end

@testset "unread arguments stay skipped when no skipped proof reads them" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    type = addnode!(e, K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO))
    family = Int32(3)
    e.declarations[family] = K.Declaration(e.paramsid, addnode!(e, K.Pi, type, prop), 0)
    # def c (a : Type) (h : T a) (n : Type) : Type := n, where nothing but the unread proof h reads a.
    witness = addnode!(e, K.App, addnode!(e, K.ConstTerm, family, 1), addnode!(e, K.Bound, 0))
    ty = addnode!(e, K.Pi, type, addnode!(e, K.Pi, witness, addnode!(e, K.Pi, type, type)))
    inner = addnode!(e, K.Lam, type, addnode!(e, K.Bound, 0))
    body = addnode!(e, K.Lam, type, addnode!(e, K.Lam, witness, inner))
    e.declarations[Int32(2)] = K.Declaration(e.paramsid, ty, body, 1)
    c = K.mkconst(e, Int32(2), Int32[])
    args = [K.mkvar(e, i, K.mksort(e, K.ZERO)) for i = 0:2]
    @test K.irrelevantargs(e, applyall(e, c, args...)) == 0b011
end

# Generated from ForwardedMatcher.lean with Lean 4.36.0:
# leanexport ForwardedMatcher -- forwardedMatcher forwardedPolymorphic.
# The polymorphic wrapper forwards both fields in reverse order and applies
# an extra trailing argument. Swapping the constructor fields changes the
# theorem's meaning, so a bogus forwarding reduction must not accept it.
@testset "forwarded matcher fields and trailing arguments" begin
    text = read(joinpath(@__DIR__, "fixtures", "regression-forwarded-matcher.ndjson"), String)
    @test verdict(text) == 0
    first = "{\"app\":{\"arg\":142,\"fn\":151},\"ie\":152}"
    second = "{\"app\":{\"arg\":140,\"fn\":152},\"ie\":153}"
    @test occursin(first, text) && occursin(second, text)
    wrong = replace(text, first => replace(first, "\"arg\":142" => "\"arg\":140"),
        second => replace(second, "\"arg\":140" => "\"arg\":142"))
    @test verdict(wrong) == 1
end

@testset "canonical leaf values after memo growth and reset" begin
    e = K.ExportEnv()
    numbers = UInt64[0, 1, UInt64(1)<<32, typemax(UInt64), typemax(UInt64)-1]
    values = K.mknat.(Ref(e), numbers)
    for i = UInt64(2):UInt64(600)
        K.mknat(e, i)
    end
    @test all(K.mknat(e, numbers[i]) == values[i] && K.natval(e, values[i]) == numbers[i] for i in eachindex(numbers))
    consts = [K.mkconst(e, Int32(i), Int32(mod(i, 31) + 1)) for i = 1:8200]
    @test all(K.mkconst(e, Int32(i), Int32(mod(i, 31) + 1)) == consts[i] for i = 1:8200)
    @test K.mkconst(e, Int32(33), Int32(1)) != K.mkconst(e, Int32(33), Int32(2))
    K.withscratch(e) do scratch
        @test K.natval(scratch, K.mknat(scratch, UInt64(0))) == 0
        @test K.constlevels(scratch, K.mkconst(scratch, Int32(33), Int32(2))) == 2
    end
    @test K.mknat(e, UInt64(0)) == values[1]
    K.resetvalues!(e)
    @test K.natval(e, K.mknat(e, UInt64(0))) == 0
end

# Recreate the same environment ordinals with different local value ordinals.
function deepcontext(e, shifted = false)
    ty = K.mksort(e, K.ZERO)
    shifted && K.mkvar(e, 0, ty)
    locals = [K.mkvar(e, i, ty) for i = 1:90]
    scope = K.EMPTY
    for value in locals
        scope = K.pushenv(e, scope, value)
    end
    scope, locals
end

@testset "deep environment lookup across scratch and resets" begin
    e = K.ExportEnv()
    env, locals = deepcontext(e)
    for i in (0, 15, 16, 17, 41, 42, 63, 89)
        @test K.envget(e, env, i) == locals[end-i]
    end
    for i in (-1, 90, typemax(Int64), big(2)^64, UInt128(1) << 64)
        @test_throws K.Verdict K.envget(e, env, i)
    end
    K.withscratch(e) do scratch
        inner, values = deepcontext(scratch, true)
        @test K.envget(scratch, inner, 42) == values[end-42]
    end
    @test K.envget(e, env, 42) == locals[end-42]
    e.store.lookup_epoch = typemax(UInt32)
    K.resetvalues!(e)
    env, locals = deepcontext(e, true)
    @test K.envget(e, env, 42) == locals[end-42]
    K.resetvalues!(e)
    env, locals = deepcontext(e)
    @test K.envget(e, env, 42) == locals[end-42]
end

# Lean 4.36.0: leanexport IrrelevantArgs -- Kirr Firr Girr mkBoxed keepTrue applyTo twice
# Equal heads whose arguments differ only in proofs or in positions the body never reads are equal.
# `build` returns a type and two values of it; the verdict says whether one may stand for the other.
function irrelevantverdict(build)
    lines = fixturelines("irrelevant-args.ndjson")
    names, x = lines[2:end], Export(lines)
    ty, left, right = build(x, names)
    P, h, t = name!(x, "irrelevantP"), name!(x, "irrelevantH"), name!(x, "irrelevantT")
    axiom!(x, P, epi!(x, ty, esort!(x, 0)))
    axiom!(x, h, eapp!(x, econst!(x, P), left))
    thm!(x, t, eapp!(x, econst!(x, P), right), econst!(x, h))
    return verdict(x)
end
const1(x, names, parts...) = econst!(x, nameid(names, parts...))
# A constant standing for a proof of `a = b` over Nat.
function proofof!(x, names, label, a, b = a)
    one = lsucc!(x, 0)
    eq = eapp!(x, econst!(x, nameid(names, "Eq"), [one]), const1(x, names, "Nat"), enat!(x, a), enat!(x, b))
    id = name!(x, label)
    axiom!(x, id, eq)
    return econst!(x, id)
end

@testset "equal heads ignore unread arguments and proofs" begin
    kirr(a, b) = (x, names) -> eapp!(x, const1(x, names, "Kirr"), enat!(x, a), enat!(x, b))
    nat(x, names) = const1(x, names, "Nat")
    build(l, r) = (x, names) -> (nat(x, names), l(x, names), r(x, names))
    @test irrelevantverdict(build(kirr(1, 2), kirr(1, 3))) == 0
    @test irrelevantverdict(build(kirr(1, 2), kirr(2, 2))) == 1
    firr(n, q) = (x, names) -> eapp!(x, const1(x, names, "Firr"), enat!(x, n), proofof!(x, names, q, n))
    @test irrelevantverdict(build(firr(1, "irrelevantQ1"), firr(1, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(firr(1, "irrelevantQ1"), firr(2, "irrelevantQ2"))) == 1
    girr(h, n) =
        (x, names) -> begin
            proof = name!(x, h)
            axiom!(x, proof, const1(x, names, "True"))
            eapp!(x, const1(x, names, "Girr"), const1(x, names, "True"), econst!(x, proof), enat!(x, n))
        end
    @test irrelevantverdict(build(girr("irrelevantH1", 7), girr("irrelevantH2", 7))) == 0
    @test irrelevantverdict(build(girr("irrelevantH1", 7), girr("irrelevantH2", 8))) == 1
end

@testset "constructor and definition proof fields are irrelevant" begin
    boxed(x, names) = eapp!(x, const1(x, names, "Boxed"), enat!(x, 1))
    function boxedvalue(head, m, q)
        return (x, names) -> eapp!(x, head(x, names), enat!(x, 1), enat!(x, m), proofof!(x, names, q, m, 1))
    end
    ctor(m, q) = boxedvalue((x, names) -> const1(x, names, "Boxed", "mk"), m, q)
    defn(m, q) = boxedvalue((x, names) -> const1(x, names, "mkBoxed"), m, q)
    build(l, r) = (x, names) -> (boxed(x, names), l(x, names), r(x, names))
    @test irrelevantverdict(build(ctor(5, "irrelevantQ1"), ctor(5, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(ctor(5, "irrelevantQ1"), ctor(6, "irrelevantQ2"))) == 1
    @test irrelevantverdict(build(defn(5, "irrelevantQ1"), defn(5, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(defn(5, "irrelevantQ1"), defn(6, "irrelevantQ2"))) == 1
end

@testset "lambda arguments are checked against the expected function type" begin
    function verdictof(f, head)
        lines = fixturelines("irrelevant-args.ndjson")
        names, x = lines[2:end], Export(lines)
        nat = const1(x, names, "Nat")
        value = eapp!(x, const1(x, names, head), f(x, nat)...)
        def!(x, name!(x, "lambdaArgument"), nat, value)
        return verdict(x)
    end
    identity(x, nat) = (elam!(x, nat, ebvar!(x, 0)), enat!(x, 2))
    wrongdomain(x, nat) = (elam!(x, epi!(x, nat, nat), ebvar!(x, 0)), enat!(x, 2))
    wrongbody(x, nat) = (elam!(x, nat, elam!(x, nat, ebvar!(x, 0))), enat!(x, 2))
    @test verdictof(identity, "applyTo") == 0
    @test verdictof(wrongdomain, "applyTo") == 1
    @test verdictof(wrongbody, "applyTo") == 1
    first2(x, nat) = (elam!(x, nat, elam!(x, nat, ebvar!(x, 1))),)
    short(x, nat) = (elam!(x, nat, ebvar!(x, 0)),)
    @test verdictof(first2, "twice") == 0
    @test verdictof(short, "twice") == 1
end

include("compact_records.jl")
