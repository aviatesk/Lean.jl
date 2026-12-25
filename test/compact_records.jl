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
        @test verdict(rewriterow(text, prefix, r"\"name\":\d+" => "\"name\":0")) == 0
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

@testset "unsafe declarations reject duplicate names" begin
    for name in (0, 3), before in (false, true)
        @test verdict(falseexport(name; before)) == 2
    end
    for name in (1, 2), before in (false, true)
        @test verdict(falseexport(name; before)) == 1
    end
end

# Two declarations of the name `n`, the first with `safety`, the second with `second`.
function twodefs(safety, second; anonymous = false)
    x = Export()
    p, n = name!(x, "P"), anonymous ? 0 : name!(x, "n")
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    def!(x, n, prop, prop; safety)
    def!(x, n, prop, prop; safety = second)
    return x
end

@testset "duplicate declarations in either safety order" begin
    for first in ("safe", "unsafe", "partial"), second in ("safe", "unsafe", "partial")
        @test verdict(twodefs(first, second)) == 1
        @test verdict(twodefs(first, second; anonymous = true)) == 1
    end
end

# `axiom P : Prop`, `axiom h : P`, `def [anonymous] : P := h` and `theorem t : P := [anonymous]`.
function anonymousdef()
    x = Export()
    p, h, t = (name!(x, s) for s in ("P", "h", "t"))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    def!(x, 0, prop, econst!(x, h))
    thm!(x, t, prop, econst!(x, 0))
    return x
end

@testset "a declaration may have the anonymous name" begin
    for style in (CANONICAL, REVERSED, SPACED)
        @test verdict(anonymousdef(); style) == 0
    end
end

@testset "eight packed digits" begin
    for n in (0, 9, 10, 99, 100, 999, 1000, 9999, 10000, 99999, 999999, 10^6, 10^7, 99999999)
        text = lpad(string(n), 8, '0')
        digits = foldr((c, x) -> (x << 8) | UInt64(c - '0'), text; init = UInt64(0))
        @test K.swardigits(digits) == K.scalardigits(digits) == n
    end
end

# Reverse the two groups in the second lane to catch cross-lane reads.
@testset "paired decimal groups" begin
    for i in 0:9999
        j = 9999 - i
        a = UInt64(K.DECIMAL4[i + 1])
        b = UInt64(K.DECIMAL4[j + 1])
        x = (a | (b << 32)) & K.DIGIT_BITS
        y = (b | (a << 32)) & K.DIGIT_BITS
        @test K.decimalpair(x, y) == (10000i + j, 10000j + i)
    end
end

# Copy entries rank variables by this: a wrong bit would merge unequal terms.
@testset "bit extraction ranks the selected variables" begin
    function reference(x, m)
        rank(i) = count_ones(m & ((UInt64(1) << i) - 1))
        return sum(i -> UInt64(isodd(x >> i)) << rank(i), filter(i -> isodd(m >> i), 0:63); init = UInt64(0))
    end
    state = 0x9e3779b97f4a7c15
    for n in 0:4000
        state = state * 0x5851f42d4c957f2d + 1
        m = n % 3 == 0 ? typemax(UInt64) >> (n % 64) : state
        x = m & (state * 0xc2b2ae3d27d4eb4f)
        @test K.extractbits(x, m) == K.portableextract(x, m) == reference(x, m)
    end
end

# Leave enough space for the same lookahead as importblock!.
function denseblock(text)
    bytes = collect(codeunits(text))
    return append!(bytes, zeros(UInt8, K.BLOCK_PAD))
end

function densefixture()
    e = K.ExportEnv()
    K.addnode!(e, 0, K.Node(K.Bound, Int32(0)))
    append!(e.nodes, fill(e.nodes[1], 99999))
    append!(e.masks, fill(e.masks[1], 99999))
    return e
end

function apptext(id, f = id - 1, a = 0)
    return "{\"app\":{\"arg\":$a,\"fn\":$f},\"ie\":$id}\n"
end

@testset "compact runs only expose validated references" begin
    e = densefixture()
    records = join(apptext(i) for i in 100000:100300)
    buf = denseblock(records)
    @test K.importblock!(K.checkgroup!, e, buf, sizeof(records), 0) == 301
    @test length(e.nodes) == length(e.masks) == 100301
    @test e.nodes[end].a == 100300
    @test e.nodes[end].b == 1
    @test K.shortspinelength(e.nodes[end]) == K.SPINE_LIMIT
    @test K.usecount(e.nodes[end - 1]) == 1
    @test e.masks[end] == 1
    for row in (apptext(100301, 100301), apptext(100301, 0, 100302), apptext(100300), apptext(100301, 0, "00"))
        bytes = denseblock(row)
        @test_throws K.Verdict K.importblock!(K.checkgroup!, e, bytes, sizeof(row), 0)
        @test length(e.nodes) == length(e.masks) == 100301
    end
    next = denseblock(apptext(100301))
    @test K.importblock!(K.checkgroup!, e, next, sizeof(apptext(100301)), 0) == 1
end

@testset "dense runs restart at the four-digit carry" begin
    e = densefixture()
    append!(e.nodes, fill(e.nodes[1], 9998))
    append!(e.masks, fill(e.masks[1], 9998))
    text = join(apptext(i) for i in 109998:110002)
    bytes = denseblock(text)
    @test K.importblock!(K.checkgroup!, e, bytes, sizeof(text), 0) == 5
    @test length(e.nodes) == length(e.masks) == 110003
    for i in 109998:110002
        @test e.nodes[i + 1].a == i
        @test e.nodes[i + 1].b == 1
    end
end

@testset "operand codes preserve universe dependence" begin
    e = densefixture()
    @test K.operandcode(e.nodes[1]) == 1
    flags = K.CLOSED | K.LEVELDEP
    code = K.operandcode(K.Node(K.App, flags, 1, 1, 0))
    @test code == K.CACHED_OPERAND | Int32(flags)
    @test K.operandcode(K.Node(K.App, K.READSZERO, 1, 1, 0)) == K.CACHED_OPERAND
    @test K.operandcode(K.Node(K.App, K.READSZERO | K.LEVELDEP, 1, 1, 0)) == K.CACHED_OPERAND | Int32(K.LEVELDEP)
    bytes = denseblock(apptext(100000) * apptext(100001, 0, 100000))
    @test K.importblock!(K.checkgroup!, e, bytes, length(bytes) - K.BLOCK_PAD, 0) == 2
    @test e.nodes[end].c == K.CACHED_OPERAND
end

@testset "operand cache distinguishes captured environments" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    x = addnode!(e, K.Bound, 0)
    pi = addnode!(e, K.Pi, x, prop)
    p = K.evaluate(e, prop, K.EMPTY, K.IDSUB)
    q = K.mkvar(e, 0, p)
    left = K.pushenv(e, K.EMPTY, p)
    right = K.pushenv(e, K.EMPTY, q)
    @test left != right
    @test K.pushenv(e, left, p) != K.pushenv(e, right, p)
    @test K.pushenv(e, K.EMPTY, p) == left
    for id in (prop, x, pi)
        app = e.nodes[addnode!(e, K.App, x, id)]
        for env in (left, right, left)
            @test K.evalarg(e, app, env, K.IDSUB) == K.evaluate(e, id, env, K.IDSUB)
        end
    end
end

@testset "cached operands retain universe substitutions" begin
    e = skipenv()
    K.enterparams!(e, Int32[7])
    level = K.universe!(e.universes, K.LParam, 7)
    id = addnode!(e, K.SortTerm, level)
    x = addnode!(e, K.Bound, 0)
    openpi = addnode!(e, K.Pi, x, id)
    app = e.nodes[addnode!(e, K.App, x, id)]
    piapp = e.nodes[addnode!(e, K.App, x, openpi)]
    sub = K.substitution(e, e.paramsid, K.levelsid(e, [K.ZERO]))
    prop = K.mksort(e, K.ZERO)
    env = K.pushenv(e, K.EMPTY, prop)
    @test K.evalarg(e, app, env, sub) == prop
    @test K.evalarg(e, app, env, K.IDSUB) != prop
    @test K.evalarg(e, app, env, sub) == prop
    for s in (sub, K.IDSUB, sub)
        @test K.evalarg(e, piapp, env, s) == K.evaluate(e, openpi, env, s)
    end
    @test K.envget(e, env, Int32(0)) == prop
    free = addnode!(e, K.Bound, 0)
    @test_throws K.Verdict K.evaluate(e, free, K.Scope(K.EMPTY, K.IDSUB))
end

@testset "packed semantic value flags" begin
    for kind in (K.KAPP, K.KBINDER), open in (false, true), pi in (false, true), typed in (false, true)
        flags = UInt32(kind) | (pi ? K.FLAG_PI : 0x00) | (typed ? K.FLAG_TYPED : 0x00) |
            (open ? K.FLAG_OPEN : K.FLAG_SHUT)
        r = K.Rec(flags, 1, 2, typemin(Int32))
        @test (r.kind, r.pi, r.typed) == (kind, pi, typed)
        @test (r.a, r.b, r.c) == (1, 2, typemin(Int32))
        @test (r.flags & K.OPENNESS) == (open ? K.FLAG_OPEN : K.FLAG_SHUT)
    end
end

@testset "dense application digit boundaries" begin
    p = K.T_APP.len + 1
    for a in (0, 9, 10, 123, 1234, 12345, 123456, 1234567, 99999999), f in (0, 1, 10, 9999999, 99999999)
        buf = denseblock(apptext(99999999, f, a))
        GC.@preserve buf begin
            base = pointer(buf)
            @test K.densefields(base, p, Val(false)) == K.appfields(base, p)
            @test K.densefields(base, p, Val(false))[1:2] == (a, f)
        end
    end
    text = apptext(100000, 99999, 12345)
    for bad in ("012345", "+12345", "12 45", "１２３４５", "", "12\x0045", "1234\xff")
        for number in ("12345", "99999")
            buf = denseblock(replace(text, number => bad))
            GC.@preserve buf @test K.densefields(pointer(buf), p, Val(false)) == (0, 0, 0)
        end
    end
    for name in ("fn", "ie")
        buf = denseblock(replace(text, name => uppercase(name)))
        GC.@preserve buf @test K.densefields(pointer(buf), p, Val(false)) == (0, 0, 0)
    end
end

@testset "nine-digit application references" begin
    p = K.T_APP.len + 1
    cases = (0, 9, 10, 99999999, 100000000, 123456789, 999999998)
    for a in cases, f in cases
        buf = denseblock(apptext(999999999, f, a))
        GC.@preserve buf begin
            base = pointer(buf)
            @test K.densefields(base, p, Val(true)) == K.appfields(base, p)
            @test K.densefields(base, p, Val(true))[1:2] == (a, f)
        end
    end
    text = apptext(999999999, 123456789, 100000000)
    for bad in ("012345678", "1234567890", "10000000x"), field in ("123456789", "100000000")
        buf = denseblock(replace(text, field => bad))
        GC.@preserve buf @test K.densefields(pointer(buf), p, Val(true)) == (0, 0, 0)
    end
end

@testset "prefix saturation preserves neighbouring fields" begin
    e = densefixture()
    bytes = denseblock(apptext(100000) * apptext(100001, 100000, 100000))
    @test K.importblock!(K.checkgroup!, e, bytes, length(bytes) - K.BLOCK_PAD, 0) == 2
    before = e.nodes[end]
    i = length(e.nodes)
    for count in (1, 2, 2, 2)
        K.recordprefix!(e, i, e.nodes[i])
        @test e.nodes[i] === K.Node(K.App, before.flags, before.packed + UInt16(count), before.a, before.b, before.c)
    end
    @test e.nodes[end].a == e.nodes[end].b == 100001
end

@testset "primitive fingerprint encoding" begin
    for n in (0, 1, 9, 10, 99, 100, 255, 1024)
        s = repeat("x", n)
        @test K.fingerprintkey(s) == "s$n:$s"
        @test K.fingerprintkey(fill(nothing, n)) == "[$n:" * repeat("n", n)
    end
    @test K.fingerprintkey(("α", Int32(-42), true, false, nothing)) == "[5:s2:αi-42;t;f;n"
    @test collect(K.FINGERPRINT_TAGS) == [string(t) for t in instances(K.TermTag)]
end
