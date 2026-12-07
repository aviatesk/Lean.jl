# Records that the compact matcher recognizes must get the verdicts of the general
# reader in every layout and under every malformed variant.

# `rewriterow(text, marker, pattern => replacement)` rewrites the first match in the
# first line of `text` that contains `marker`.
function rewriterow(text, marker, change)
    lines = split(text, "\n")
    i = findfirst(contains(marker), lines)
    lines[i] = replace(lines[i], change; count = 1)
    return join(lines, "\n")
end

# `axiom P : Prop`, `axiom h : P` and a constant `c : (A : Sort _) -> P := fun A => h`
# of the given kind with `n` universe parameters.
function constantrecord!(x, kind, c, ty, val; params, hints, safety, unsafe)
    if kind == "def"
        def!(x, c, ty, val; params, hints, safety)
    end
    if kind == "opaque"
        opaque!(x, c, ty, val; params, unsafe)
    end
    if kind == "thm"
        thm!(x, c, ty, val; params)
    end
    return x
end

function constantexport(kind; n = 0, duplicate = false, hints = "abbrev", safety = "safe", unsafe = false)
    x = Export()
    p, h, c = (name!(x, s) for s in ("P", "h", "c"))
    params = Int[name!(x, "u$i") for i in 1:n]
    domain = esort!(x, isempty(params) ? 0 : lparam!(x, last(params)))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    if duplicate
        (params[1] = last(params))
    end
    ty, val = epi!(x, domain, prop), elam!(x, domain, econst!(x, h))
    return constantrecord!(x, kind, c, ty, val; params, hints, safety, unsafe)
end

@testset "compact constant records" begin
    for style in (CANONICAL, REVERSED, SPACED), kind in ("def", "opaque", "thm")
        for n in (0, 8, 9)
            @test verdict(constantexport(kind; n); style) == 0
        end
        for n in (8, 9)
            @test verdict(constantexport(kind; n, duplicate = true); style) == 1
        end
    end
    for style in (CANONICAL, REVERSED), hints in ("abbrev", "opaque", "regular", (; regular = 0), (; regular = 123456))
        @test verdict(constantexport("def"; hints); style) == 0
    end
    for hints in ((; regular = -1), (; regular = 2147483647), (; regular = "3"))
        @test verdict(constantexport("def"; hints)) == 1
    end
    for safety in ("unsafe", "partial")
        @test verdict(constantexport("def"; safety)) == 2
    end
    @test verdict(constantexport("opaque"; unsafe = true)) == 2
end

@testset "malformed compact constant records" begin
    for (kind, prefix) in (("def", "{\"def\""), ("opaque", "{\"opaque\""), ("thm", "{\"thm\""))
        text = exporttext(constantexport(kind; n = 1))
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
    axiom!(x, name!(x, "A"), esort!(x, top); params = [u])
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
function letexport(; nondep = false)
    x = Export()
    p, h, c = name!(x, "P"), name!(x, "h"), name!(x, "c")
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    def!(x, c, prop, elet!(x, prop, econst!(x, h), ebvar!(x, 0); name = name!(x, "y"), nondep))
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
    x = pairexport((4, 9), (4, 8); projected = true)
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

# `axiom P : Prop`, `axiom h : P`, an unsafe or partial `u : P := h` and a theorem `t : P` whose proof is
# `u` when `use` is set and `h` otherwise.
function unsafeuseexport(; use, safety = "unsafe", opaque = false)
    x = Export()
    p, h, u, t = (name!(x, s) for s in ("P", "h", "u", "t"))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    opaque ? opaque!(x, u, prop, econst!(x, h); unsafe = true) : def!(x, u, prop, econst!(x, h); safety)
    thm!(x, t, prop, econst!(x, use ? u : h))
    return x
end

@testset "safe declarations cannot use unsafe constants" begin
    for safety in ("unsafe", "partial"), use in (true, false)
        @test verdict(unsafeuseexport(; use, safety)) == (use ? 1 : 2)
    end
    @test verdict(unsafeuseexport(; use = true, opaque = true)) == 1
    @test verdict(unsafeuseexport(; use = false, opaque = true)) == 2
end

function unsafedefrecord(name)
    return "{\"def\":{\"all\":[$name],\"hints\":\"opaque\",\"levelParams\":[],\"name\":$name," *
           "\"safety\":\"unsafe\",\"type\":1,\"value\":1}}"
end

# `False` with its recursor.
const FALSE_EXPORT_ROWS = [
    HEADER,
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}",
    "{\"ie\":0,\"sort\":0}",
    "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"rec\"}}",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"u\"}}",
    "{\"il\":1,\"param\":3}",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"motive\"}}",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"t\"}}",
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}",
    "{\"ie\":2,\"sort\":1}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":5,\"type\":1},\"ie\":3}",
    "{\"bvar\":1,\"ie\":4}",
    "{\"bvar\":0,\"ie\":5}",
    "{\"app\":{\"arg\":5,\"fn\":4},\"ie\":6}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":6,\"name\":5,\"type\":1},\"ie\":7}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":4,\"type\":3},\"ie\":8}",
]

const FALSE_EXPORT_GROUP =
    "{\"inductive\":{\"ctors\":[],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false," *
    "\"levelParams\":[3],\"name\":2,\"numIndices\":0,\"numMinors\":0,\"numMotives\":1," *
    "\"numParams\":0,\"rules\":[],\"type\":8}],\"types\":[{\"all\":[1],\"ctors\":[]," *
    "\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1," *
    "\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"

# Optionally preceded or followed by an unsafe definition named like `name`
# (1 is `False`, 2 is `False.rec`, 3 is another name, 0 is anonymous).
function falseexport(name; before = false)
    unsafedef = unsafedefrecord(name)
    tail = before ? [unsafedef, FALSE_EXPORT_GROUP] : [FALSE_EXPORT_GROUP, unsafedef]
    return join([FALSE_EXPORT_ROWS; tail], "\n") * "\n"
end

@testset "unsafe declarations reject duplicate and anonymous names" begin
    @test verdict(falseexport(3)) == 2
    for name in (0, 1, 2), before in (false, true)
        @test verdict(falseexport(name; before)) == 1
    end
end

# Two declarations of the name `n`, the first with `safety`, the second with `second`.
function twodefs(safety, second)
    x = Export()
    p, n = name!(x, "P"), name!(x, "n")
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    def!(x, n, prop, prop; safety)
    def!(x, n, prop, prop; safety = second)
    return x
end

@testset "duplicate declarations in either safety order" begin
    for first in ("safe", "unsafe", "partial"), second in ("safe", "unsafe", "partial")
        @test verdict(twodefs(first, second)) == 1
    end
end
