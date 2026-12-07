# Most exported literals and kernel arithmetic fit in a word. Preserve exact
# arithmetic across the word boundary and promote only when necessary.
natadd(x, y) = x + y
function natadd(x::UInt64, y::UInt64)
    n, overflow = Base.add_with_overflow(x, y)
    overflow ? BigInt(x) + y : n
end
natmul(x, y) = x * y
function natmul(x::UInt64, y::UInt64)
    n, overflow = Base.mul_with_overflow(x, y)
    overflow ? BigInt(x) * y : n
end

function stringpath(e::ExportEnv, xs...)::Int32
    id = Int32(1)
    for x in xs
        id = get(e.parts, (id, x), Int32(0))
    end
    haskey(e.declarations, id) || decline("missing string literal primitive")
    id
end
# Check the types of the constants a string literal expands to.
function stringops!(e::ExportEnv)
    isempty(e.stringops) || return
    string, chars, list = stringpath(e, "String"), stringpath(e, "Char"), stringpath(e, "List")
    nil, cons = stringpath(e, "List", "nil"), stringpath(e, "List", "cons")
    ofnat, oflist = stringpath(e, "Char", "ofNat"), stringpath(e, "String", "ofList")
    first(e.nat) != 0 || decline("string literal without validated Nat")
    nomemo, e.nomemo = e.nomemo, true
    try
        checkstringtypes(e, string, chars, list, nil, cons, ofnat, oflist)
    finally
        e.nomemo = nomemo
    end
    append!(e.stringops, [string, chars, nil, cons, ofnat, oflist])
end
function primitivetype(e::ExportEnv, i::Int32, us::Vector{Int32})::Value
    d = e.declarations[i]
    length(declparams(e, d)) == length(us) || reject("incorrect string primitive universes")
    evaluate(e, d.ty, scope(e, d.paramsid, levelsid(e, us)))
end
function specialize(e::ExportEnv, t::Value, arg::Value, dom::Value)::Value
    ispi(e, t) || reject("expected a string primitive function")
    rigid(e, binderdom(e, t), dom) || reject("incorrect string primitive type")
    enter(e, t, arg)
end
function checkstringtypes(e::ExportEnv, string, chars, list, nil, cons, ofnat, oflist)
    star = mksort(e, universe!(e.universes, LSucc, ZERO))
    same(a, b) = rigid(e, a, b) || reject("incorrect string primitive type")
    same(primitivetype(e, string, NOLEVELS), star)
    same(primitivetype(e, chars, NOLEVELS), star)
    char, nat = mkconst(e, chars, NOLEVELS), mkconst(e, first(e.nat), NOLEVELS)
    us = Int32[ZERO]
    listchar = applyval(e, mkconst(e, list, us), char)
    same(specialize(e, primitivetype(e, list, us), char, star), star)
    same(specialize(e, primitivetype(e, nil, us), char, star), listchar)
    c = specialize(e, specialize(e, primitivetype(e, cons, us), char, star), mkvar(e, 0, char), char)
    same(specialize(e, c, mkvar(e, 0, listchar), listchar), listchar)
    same(specialize(e, primitivetype(e, ofnat, NOLEVELS), mkvar(e, 0, nat), nat), char)
    same(
        specialize(e, primitivetype(e, oflist, NOLEVELS), mkvar(e, 0, listchar), listchar),
        mkconst(e, string, NOLEVELS)
    )
end

function expandstring(e::ExportEnv, text::String)::Value
    stringops!(e)
    _, chars, nil, cons, ofnat, oflist = e.stringops
    char = mkconst(e, chars, NOLEVELS)
    us = levelsid(e, Int32[ZERO])
    xs = applyval(e, mkconst(e, nil, us), char)
    pushchar = applyval(e, mkconst(e, cons, us), char)
    tochar = mkconst(e, ofnat, NOLEVELS)
    for c in Iterators.reverse(text)
        x = applyval(e, tochar, mknat(e, UInt64(UInt32(c))))
        xs = apply(e, pushchar, Value[x, xs])
    end
    applyval(e, mkconst(e, oflist, NOLEVELS), xs)
end

function computeop(e::ExportEnv, op::Symbol, x, y)::Value
    op == :add && return mknat(e, natadd(x, y))
    op == :mul && return mknat(e, natmul(x, y))
    op == :sub && return mknat(e, x > y ? x - y : UInt64(0))
    op == :pow && return natpow(e, x, y)
    op == :shiftLeft && return natshift(e, x, y)
    op == :shiftRight && return mknat(e, y >= ndigits(x, base = 2) ? UInt64(0) : x >> Int(y))
    op == :div && return mknat(e, iszero(y) ? UInt64(0) : div(x, y))
    op == :mod && return mknat(e, iszero(y) ? x : mod(x, y))
    op == :gcd && return mknat(e, gcd(x, y))
    op == :land && return mknat(e, x & y)
    op == :lor && return mknat(e, x | y)
    op == :xor && return mknat(e, xor(x, y))
    op in (:beq, :ble) || error("unknown native numeral operation")
    _, f, t = e.bools
    mkconst(e, (op == :beq ? x == y : x <= y) ? t : f, NOLEVELS)
end
function natpow(e::ExportEnv, x, y)::Value
    x <= 1 && return mknat(e, iszero(y) ? UInt64(1) : x)
    bits = ndigits(x, base = 2)
    y <= div(8_000_000, bits) || decline("numeral allocation limit")
    x isa UInt64 && y <= div(64, bits) && return mknat(e, x^Int(y))
    mknat(e, BigInt(x)^Int(y))
end
function natshift(e::ExportEnv, x, y)::Value
    x == 0 && return mknat(e, UInt64(0))
    bits = ndigits(x, base = 2)
    y <= 8_000_000 - bits || decline("numeral allocation limit")
    x isa UInt64 && y <= 64 - bits && return mknat(e, x << Int(y))
    mknat(e, BigInt(x) << Int(y))
end

# Establish the defining equations on symbolic arguments. This enables native
# computation only for the checked implementation of the operation, even if
# the input gives an unrelated definition the same name and type.
function certifyop!(e::ExportEnv, id)
    nat = e.nat[1]
    nat == 0 && return
    parent, label = e.parts[id]
    parent == nat || return
    label in ("add", "mul", "pow", "sub", "beq", "ble", "shiftLeft") || return
    isempty(declparams(e, e.declarations[id])) || return
    fuel, nomemo = e.fuel, e.nomemo
    e.fuel, e.nomemo = 400_000, true
    try
        certified(e, id, Symbol(label)) && (e.native[id] = Symbol(label))
    catch err
        err isa Verdict || rethrow()
    finally
        e.fuel, e.nomemo = fuel, nomemo
    end
end
struct Arithmetic
    e::ExportEnv
    nat::Value
    zero::Value
    succ::Value
    x::Value
    y::Value
end
c(a::Arithmetic, i) = mkconst(a.e, i, NOLEVELS)
s(a::Arithmetic, v::Value) = applyval(a.e, a.succ, v)
call(a::Arithmetic, f, x::Value, y::Value) = apply(a.e, c(a, f), Value[x, y])
eq(a::Arithmetic, x::Value, y::Value) = defeq(a.e, x, y)
function certified(e::ExportEnv, id, op::Symbol)::Bool
    natc = mkconst(e, e.nat[1], NOLEVELS)
    a = Arithmetic(
        e,
        natc,
        mkconst(e, e.nat[2], NOLEVELS),
        mkconst(e, e.nat[3], NOLEVELS),
        mkvar(e, 0, natc),
        mkvar(e, 1, natc)
    )
    ty = evaluate(e, e.declarations[id].ty, Scope(EMPTY, IDSUB))
    cod = peel(e, peel(e, ty, a.x), a.y)
    result = op in (:beq, :ble) ? e.bools[1] : e.nat[1]
    result != 0 && rigid(e, cod, c(a, result)) || return false
    op == :add && return certifiedadd(a, id)
    op in (:mul, :pow) && return certifiedmul(a, id, op)
    op == :sub && return certifiedsub(a, id)
    op == :shiftLeft && return certifiedshift(a, id)
    certifiedcompare(a, id, op)
end
certifiedadd(a::Arithmetic, f) =
    eq(a, call(a, f, a.x, a.zero), a.x) && eq(a, call(a, f, a.x, s(a, a.y)), s(a, call(a, f, a.x, a.y)))
function certifiedmul(a::Arithmetic, f, op::Symbol)::Bool
    lower = op == :mul ? :add : :mul
    g = get(a.e.parts, (a.e.nat[1], String(lower)), 0)
    get(a.e.native, g, :none) == lower || return false
    eq(a, call(a, f, a.x, a.zero), op == :mul ? a.zero : s(a, a.zero)) || return false
    step = call(a, f, a.x, s(a, a.y))
    eq(a, step, call(a, g, call(a, f, a.x, a.y), a.x)) || eq(a, step, call(a, g, a.x, call(a, f, a.x, a.y)))
end
function certifiedsub(a::Arithmetic, f)::Bool
    p = get(a.e.parts, (a.e.nat[1], "pred"), 0)
    haskey(a.e.declarations, p) && isempty(declparams(a.e, a.e.declarations[p])) || return false
    pred(v) = applyval(a.e, c(a, p), v)
    pt = evaluate(a.e, a.e.declarations[p].ty, Scope(EMPTY, IDSUB))
    rigid(a.e, peel(a.e, pt, a.x), a.nat) || return false
    eq(a, pred(a.zero), a.zero) && eq(a, pred(s(a, a.x)), a.x) && eq(a, call(a, f, a.x, a.zero), a.x) &&
        eq(a, call(a, f, a.x, s(a, a.y)), pred(call(a, f, a.x, a.y)))
end
function certifiedshift(a::Arithmetic, f)::Bool
    mul = get(a.e.parts, (a.e.nat[1], "mul"), 0)
    get(a.e.native, mul, :none) == :mul || return false
    two = call(a, mul, mknat(a.e, UInt64(2)), a.x)
    eq(a, call(a, f, a.x, a.zero), a.x) && eq(a, call(a, f, a.x, s(a, a.y)), call(a, f, two, a.y))
end
function certifiedcompare(a::Arithmetic, f, op::Symbol)::Bool
    _, fid, tid = a.e.bools
    eq(a, call(a, f, a.zero, a.zero), c(a, tid)) &&
        eq(a, call(a, f, a.zero, s(a, a.y)), c(a, op == :ble ? tid : fid)) &&
        eq(a, call(a, f, s(a, a.x), a.zero), c(a, fid)) && eq(a, call(a, f, s(a, a.x), s(a, a.y)), call(a, f, a.x, a.y))
end
