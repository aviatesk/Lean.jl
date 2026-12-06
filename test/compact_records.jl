# Records that the compact matcher recognizes must get the verdicts of the general
# reader in every layout and under every malformed variant.

# `rewriterow(text, marker, pattern => replacement)` rewrites the first match in the
# first line of `text` that contains `marker`.
function rewriterow(text, marker, change)
    lines = split(text, "\n")
    i = findfirst(contains(marker), lines)
    lines[i] = replace(lines[i], change; count=1)
    return join(lines, "\n")
end

# `axiom P : Prop`, `axiom h : P` and a constant `c : (A : Sort _) -> P := fun A => h`
# of the given kind with `n` universe parameters.
function constantexport(kind; n=0, duplicate=false, hints="abbrev", safety="safe", unsafe=false)
    x = Export()
    p, h, c = (name!(x, s) for s in ("P", "h", "c"))
    params = Int[name!(x, "u$i") for i in 1:n]
    domain = esort!(x, isempty(params) ? 0 : lparam!(x, last(params)))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    duplicate && (params[1] = last(params))
    ty, val = epi!(x, domain, prop), elam!(x, domain, econst!(x, h))
    kind == "def" && def!(x, c, ty, val; params, hints, safety)
    kind == "opaque" && opaque!(x, c, ty, val; params, unsafe)
    kind == "thm" && thm!(x, c, ty, val; params)
    return x
end

@testset "compact constant records" begin
    for style in (CANONICAL, REVERSED, SPACED), kind in ("def", "opaque", "thm")
        for n in (0, 8, 9)
            @test verdict(constantexport(kind; n); style) == 0
        end
        for n in (8, 9)
            @test verdict(constantexport(kind; n, duplicate=true); style) == 1
        end
    end
    for style in (CANONICAL, REVERSED), hints in ("abbrev", "opaque", "regular", (; regular=0), (; regular=123456))
        @test verdict(constantexport("def"; hints); style) == 0
    end
    for hints in ((; regular=-1), (; regular=2147483647), (; regular="3"))
        @test verdict(constantexport("def"; hints)) == 1
    end
    for safety in ("unsafe", "partial")
        @test verdict(constantexport("def"; safety)) == 2
    end
    @test verdict(constantexport("opaque"; unsafe=true)) == 2
end

@testset "malformed compact constant records" begin
    for (kind, prefix) in (("def", "{\"def\""), ("opaque", "{\"opaque\""), ("thm", "{\"thm\""))
        text = exporttext(constantexport(kind; n=1))
        @test verdict(text) == 0
        @test verdict(rewriterow(text, prefix, r"\"all\":\[(\d+)\]" => s"\"all\":[\1,\1]")) == 0
        @test verdict(rewriterow(text, prefix, r"\"value\":\d+" => "\"value\":99999999")) == 1
        @test verdict(rewriterow(text, prefix, r"\"type\":\d+" => "\"type\":99999999")) == 1
        @test verdict(rewriterow(text, prefix, r"\"name\":\d+" => "\"name\":99999999")) == 1
        @test verdict(rewriterow(text, prefix, r"\"levelParams\":\[\d+\]" => "\"levelParams\":[99999999]")) == 1
        @test verdict(rewriterow(text, prefix, r"\"name\":\d+" => "\"name\":0")) == 1
        @test verdict(rewriterow(text, prefix, "\"value\":" => "\"extra\":0,\"value\":")) == 0
        @test verdict(rewriterow(text, prefix, "}}" => "}} ")) == 0
        @test verdict(rewriterow(text, prefix, "\"value\":" => "\"\\u0076alue\":")) == 0
        @test verdict(rewriterow(text, prefix, "\"value\":" => "\"value\":0,\"\\u0076alue\":")) == 1
    end
    text = exporttext(constantexport("def"))
    @test verdict(rewriterow(text, "{\"def\"", "\"safe\"" => "\"unsafe\"")) == 2
    @test verdict(rewriterow(text, "{\"def\"", "\"abbrev\"" => "{\"regular\":3}")) == 0
    @test verdict(rewriterow(text, "{\"def\"", "\"safety\":\"safe\"," => "")) == 0
    text = exporttext(constantexport("opaque"))
    @test verdict(rewriterow(text, "{\"opaque\"", "\"isUnsafe\":false" => "\"isUnsafe\":true")) == 2
    @test verdict(rewriterow(text, "{\"opaque\"", "\"isUnsafe\":false," => "")) == 0
end

# Axioms named `n.<v>` for each component `v`; equal components intern to one name.
function numbernames(values)
    x = Export()
    base, ty = name!(x, "n"), esort!(x, 0)
    for v in values
        axiom!(x, name!(x, v, base), ty)
    end
    return x
end

@testset "numeric name components beyond the export ID range" begin
    wide = [2^31, 2^32 + 7, 10^17, 10^18 - 1, 10^18, typemax(Int)]
    @test verdict(numbernames(wide)) == 0
    for v in wide, style in (CANONICAL, SPACED)
        @test verdict(numbernames([v, v]); style) == 1
    end
    @test verdict(numbernames([10^18 - 1, 10^18])) == 0
    @test verdict(numbernames([BigInt(typemax(Int)) + 1])) == 1
    text = exporttext(numbernames([5]))
    @test verdict(replace(text, "\"i\":5" => "\"i\":-5")) == 1
    @test verdict(replace(text, "\"i\":5" => "\"i\":05")) == 1
    @test verdict(replace(text, "\"i\":5" => "\"i\":5000000000000000000000")) == 1
    @test verdict(replace(text, "\"i\":5" => "\"i\":123456789012345678")) == 0
    @test verdict(replace(text, "\"i\":5" => "\"i\":1234567890123456789")) == 0
    @test verdict(replace(text, "\"i\":5" => "\"i\":99999999999999999999")) == 1
    @test verdict(replace(text, "\"i\":5" => "\"i\":12345678x")) == 1
end

function levelexport()
    x = Export()
    u = name!(x, "u")
    one, lu = lsucc!(x, 0), lparam!(x, u)
    top = limax!(x, lu, lmax!(x, one, lu))
    axiom!(x, name!(x, "A"), esort!(x, top); params=[u])
    return x
end

@testset "compact level records" begin
    x = levelexport()
    for style in (CANONICAL, REVERSED, SPACED)
        @test verdict(x; style) == 0
    end
    text = exporttext(x)
    @test verdict(replace(text, "\"succ\":0" => "\"succ\":50")) == 1
    @test verdict(replace(text, r"\"param\":\d+" => "\"param\":99")) == 1
    @test verdict(replace(text, r"\"max\":\[\d+,\d+\]" => "\"max\":[1,50]")) == 1
    @test verdict(replace(text, r"\"max\":\[\d+,\d+\]" => "\"max\":[50,1]")) == 1
    @test verdict(replace(text, r"\"imax\":\[\d+,\d+\]" => "\"imax\":[1]")) == 1
    @test verdict(replace(text, r"\"imax\":\[\d+,\d+\]" => "\"imax\":[1,2,]")) == 1
    @test verdict(replace(text, "\"succ\":0}" => "\"succ\":0,\"succ\":0}")) == 1
end

# `def c : P := let y : P := h; y`
function letexport(; nondep=false)
    x = Export()
    p, h, c = name!(x, "P"), name!(x, "h"), name!(x, "c")
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    def!(x, c, prop, elet!(x, prop, econst!(x, h), ebvar!(x, 0); name=name!(x, "y"), nondep))
    return x
end

@testset "compact let records" begin
    for nondep in (false, true), style in (CANONICAL, REVERSED, SPACED)
        @test verdict(letexport(; nondep); style) == 0
    end
    text = exporttext(letexport())
    for field in ("body", "type", "value", "name")
        @test verdict(rewriterow(text, "\"letE\"", Regex("\"$field\":\\d+") => "\"$field\":99999999")) == 1
    end
    @test verdict(replace(text, "\"nondep\":false" => "\"nondep\":true")) == 0
    @test verdict(replace(text, "\"nondep\":false" => "\"nondep\":1")) == 0
    @test verdict(replace(text, "\"nondep\":false," => "")) == 0
    @test verdict(replace(text, "\"nondep\":false" => "\"nondep\":null,\"nondep\":null")) == 1
end

@testset "compact projection records" begin
    x = pairexport((4, 9), (4, 8); projected=true)
    for style in (CANONICAL, REVERSED, SPACED)
        @test verdict(x; style) == 0
    end
    text = exporttext(x)
    for field in ("struct", "typeName")
        change = Regex("\"$field\":\\d+") => "\"$field\":99999999"
        @test verdict(rewriterow(text, "\"proj\"", change)) == 1
    end
    @test verdict(replace(text, "\"idx\":0" => "\"idx\":2147483647")) == 1
    @test verdict(replace(text, "\"idx\":0" => "\"idx\":-1")) == 1
end
