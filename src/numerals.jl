# Most exported literals and kernel arithmetic fit in a word. Preserve exact
# arithmetic across the word boundary and promote only when necessary.
function natadd(x, y)
    return x + y
end
function natadd(x::UInt64, y::UInt64)
    n, overflow = Base.add_with_overflow(x, y)
    return overflow ? BigInt(x) + y : n
end
function natmul(x, y)
    return x * y
end
function natmul(x::UInt64, y::UInt64)
    n, overflow = Base.mul_with_overflow(x, y)
    return overflow ? BigInt(x) * y : n
end

function stringpath(e::ExportEnv, xs...)::Int32
    id = Int32(1)
    for x in xs
        id = get(e.parts, (id, x), Int32(0))
    end
    if !(haskey(e.declarations, id))
        if id in e.unsafenames
            undeclared(e, id)
        end
        decline("missing string literal primitive")
    end
    return id
end
# Check the declared family before looking up expansion helpers. A missing
# helper can be inconclusive, but an incompatible String cannot type a literal.
function checkstringfamily(e::ExportEnv, id::Int32)
    if !haskey(e.families, id) || !isempty(declparams(e, e.declarations[id]))
        reject("string literal requires the canonical String inductive")
    end
    np, ni, ctors = e.families[id]
    ctor = get(e.parts, (id, "ofByteArray"), Int32(0))
    if np != 0 || ni != 0 || length(ctors) != 1 || only(ctors) != ctor || e.constructors[ctor][3] != 2
        reject("string literal requires String.ofByteArray with two fields")
    end
    return nothing
end

# Check the types of the constants a string literal expands to.
function stringops!(e::ExportEnv)
    if !(isempty(e.stringops))
        return
    end
    string = stringpath(e, "String")
    checkstringfamily(e, string)
    chars, list = stringpath(e, "Char"), stringpath(e, "List")
    nil, cons = stringpath(e, "List", "nil"), stringpath(e, "List", "cons")
    ofnat, oflist = stringpath(e, "Char", "ofNat"), stringpath(e, "String", "ofList")
    if !(first(e.nat) != 0)
        decline("string literal without validated Nat")
    end
    nomemo, e.nomemo = e.nomemo, true
    try
        checkstringtypes(e, string, chars, list, nil, cons, ofnat, oflist)
    finally
        e.nomemo = nomemo
    end
    return append!(e.stringops, [string, chars, nil, cons, ofnat, oflist])
end
function primitivetype(e::ExportEnv, i::Int32, us::Vector{Int32})::Value
    d = e.declarations[i]
    if !(length(declparams(e, d)) == length(us))
        reject("incorrect string primitive universes")
    end
    return evaluate(e, d.ty, scope(e, d.paramsid, levelsid(e, us)))
end
function specialize(e::ExportEnv, t::Value, arg::Value, dom::Value)::Value
    if !(ispi(e, t))
        reject("expected a string primitive function")
    end
    if !(rigid(e, binderdom(e, t), dom))
        reject("incorrect string primitive type")
    end
    return enter(e, t, arg)
end
function samestringtype(e::ExportEnv, a, b)::Bool
    if !rigid(e, a, b)
        reject("incorrect string primitive type")
    end
    return true
end
function checkstringtypes(e::ExportEnv, string, chars, list, nil, cons, ofnat, oflist)
    star = mksort(e, universe!(e.universes, LSucc, ZERO))
    samestringtype(e, primitivetype(e, string, NOLEVELS), star)
    samestringtype(e, primitivetype(e, chars, NOLEVELS), star)
    char = mkconst(e, chars, NOLEVELS)
    us = Int32[ZERO]
    listchar = applyval(e, mkconst(e, list, us), char)
    samestringtype(e, specialize(e, primitivetype(e, list, us), char, star), star)
    samestringtype(e, specialize(e, primitivetype(e, nil, us), char, star), listchar)
    return checkstringconversions(
        e,
        string,
        ofnat,
        oflist,
        char,
        listchar,
        specialize(e, primitivetype(e, cons, us), char, star),
    )
end
# The `List.cons`, `Char.ofNat` and `String.mk` types, given the cons type specialized to `char`.
function checkstringconversions(e::ExportEnv, string, ofnat, oflist, char::Value, listchar::Value, constype::Value)
    nat = mkconst(e, first(e.nat), NOLEVELS)
    c = specialize(e, constype, mkvar(e, 0, char), char)
    samestringtype(e, specialize(e, c, mkvar(e, 0, listchar), listchar), listchar)
    samestringtype(e, specialize(e, primitivetype(e, ofnat, NOLEVELS), mkvar(e, 0, nat), nat), char)
    return samestringtype(
        e,
        specialize(e, primitivetype(e, oflist, NOLEVELS), mkvar(e, 0, listchar), listchar),
        mkconst(e, string, NOLEVELS),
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
    return applyval(e, mkconst(e, oflist, NOLEVELS), xs)
end

function computeop(e::ExportEnv, op::Symbol, x, y)::Value
    if op == :add
        return mknat(e, natadd(x, y))
    end
    if op == :mul
        return mknat(e, natmul(x, y))
    end
    if op == :pow
        return natpow(e, x, y)
    end
    if op == :shiftLeft
        return natshift(e, x, y)
    end
    return computesmall(e, op, x, y)
end
function computesmall(e::ExportEnv, op::Symbol, x, y)::Value
    if op == :sub
        return mknat(e, x > y ? x - y : UInt64(0))
    end
    if op == :shiftRight
        return mknat(e, y >= ndigits(x; base = 2) ? UInt64(0) : x >> Int(y))
    end
    if op == :div
        return mknat(e, iszero(y) ? UInt64(0) : div(x, y))
    end
    if op == :mod
        return mknat(e, iszero(y) ? x : mod(x, y))
    end
    if op == :gcd
        return mknat(e, gcd(x, y))
    end
    return computelogic(e, op, x, y)
end
function computelogic(e::ExportEnv, op::Symbol, x, y)::Value
    if op == :land
        return mknat(e, x & y)
    end
    if op == :lor
        return mknat(e, x | y)
    end
    if op == :xor
        return mknat(e, xor(x, y))
    end
    if !(op in (:beq, :ble))
        error("unknown native numeral operation")
    end
    _, f, t = e.bools
    return mkconst(e, (op == :beq ? x == y : x <= y) ? t : f, NOLEVELS)
end
function natpow(e::ExportEnv, x, y)::Value
    if x <= 1
        return mknat(e, iszero(y) ? UInt64(1) : x)
    end
    bits = ndigits(x; base = 2)
    if !(y <= div(32_000_000, bits))
        decline("numeral allocation limit")
    end
    if x isa UInt64 && y <= div(64, bits)
        return mknat(e, x^Int(y))
    end
    return mknat(e, BigInt(x)^Int(y))
end
function natshift(e::ExportEnv, x, y)::Value
    if x == 0
        return mknat(e, UInt64(0))
    end
    bits = ndigits(x; base = 2)
    if !(y <= 32_000_000 - bits)
        decline("numeral allocation limit")
    end
    if x isa UInt64 && y <= 64 - bits
        return mknat(e, x << Int(y))
    end
    return mknat(e, BigInt(x) << Int(y))
end

# Establish the defining equations on symbolic arguments. This enables native
# computation only for the checked implementation of the operation, even if
# the input gives an unrelated definition the same name and type.
const FUEL_OPS = (:div, :mod, :gcd, :land, :lor, :xor)
const NAT_LABELS = string.((:add, :mul, :pow, :sub, :beq, :ble, :shiftLeft, :shiftRight, FUEL_OPS...))
function certifyop!(e::ExportEnv, id)
    parent, label = e.parts[id]
    if iszero(e.nat[1]) || parent != e.nat[1] || !(label in NAT_LABELS)
        return
    end
    if !isempty(declparams(e, e.declarations[id]))
        reject("invalid native Nat signature")
    end
    op = Symbol(label)
    if !isempty(e.deferred) || e.fuel <= 1 || !prerequisite(e, op)
        return
    end
    if certifynative!(e, id, op)
        e.native[id] = op
    elseif !(op in FUEL_OPS)
        reject("invalid defining equations for Nat.$label")
    end
    return nothing
end
function prerequisite(e::ExportEnv, op)
    dependency = op == :mul ? :add : op in (:pow, :shiftLeft) ? :mul : op == :shiftRight ? :div : nothing
    if isnothing(dependency)
        return true
    end
    id = get(e.parts, (e.nat[1], String(dependency)), 0)
    return get(e.native, id, :none) == dependency
end
# A failed symbolic match must leave neither branch assumptions nor scratch handles behind.
function certifynative!(e::ExportEnv, id, op)
    fuel, nomemo, expensive, depth = e.fuel, e.nomemo, e.expensive, e.depth
    stack, exprs = length(e.stack), length(e.exprstack)
    budget = min(fuel - 1, 400_000)
    e.fuel, e.nomemo, e.expensive = budget, true, true
    return try
        withscratch(certified, e, id, op)
    catch err
        if !(err isa UnsupportedRecursion || (op in FUEL_OPS && err isa Verdict))
            rethrow()
        end
        false
    finally
        truncate!(e.stack, stack)
        truncate!(e.exprstack, exprs)
        e.fuel = fuel - (budget - e.fuel)
        e.nomemo, e.expensive, e.depth = nomemo, expensive, depth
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
function c(a::Arithmetic, i)
    return mkconst(a.e, i, NOLEVELS)
end
function s(a::Arithmetic, v::Value)
    return applyval(a.e, a.succ, v)
end
function call(a::Arithmetic, f, x::Value, y::Value)
    return apply(a.e, c(a, f), Value[x, y])
end
function eq(a::Arithmetic, x::Value, y::Value)
    return defeq(a.e, x, y)
end
function certified(e::ExportEnv, id, op::Symbol)::Bool
    natc = mkconst(e, e.nat[1], NOLEVELS)
    a = Arithmetic(
        e,
        natc,
        mkconst(e, e.nat[2], NOLEVELS),
        mkconst(e, e.nat[3], NOLEVELS),
        mkvar(e, 0, natc),
        mkvar(e, 1, natc),
    )
    ty = evaluate(e, e.declarations[id].ty, Scope(EMPTY, IDSUB))
    cod = peel(e, peel(e, ty, a.x), a.y)
    result = op in (:beq, :ble) ? e.bools[1] : e.nat[1]
    if !(result != 0 && rigid(e, cod, c(a, result)))
        return false
    end
    return certifiedby(a, id, op)
end
function certifiedby(a::Arithmetic, id, op::Symbol)::Bool
    if op == :add
        return certifiedadd(a, id)
    end
    if op in (:mul, :pow)
        return certifiedmul(a, id, op)
    end
    if op == :sub
        return certifiedsub(a, id)
    end
    if op in (:shiftLeft, :shiftRight)
        return certifiedshift(a, id, op)
    end
    if op in FUEL_OPS
        return verifyrecursion(a, id, op)
    end
    return certifiedcompare(a, id, op)
end
function certifiedadd(a::Arithmetic, f)
    return eq(a, call(a, f, a.x, a.zero), a.x) && eq(a, call(a, f, a.x, s(a, a.y)), s(a, call(a, f, a.x, a.y)))
end
function certifiedmul(a::Arithmetic, f, op::Symbol)::Bool
    lower = op == :mul ? :add : :mul
    g = get(a.e.parts, (a.e.nat[1], String(lower)), 0)
    if !(get(a.e.native, g, :none) == lower)
        return false
    end
    if !(eq(a, call(a, f, a.x, a.zero), op == :mul ? a.zero : s(a, a.zero)))
        return false
    end
    step = call(a, f, a.x, s(a, a.y))
    return eq(a, step, call(a, g, call(a, f, a.x, a.y), a.x)) || eq(a, step, call(a, g, a.x, call(a, f, a.x, a.y)))
end
function certifiedsub(a::Arithmetic, f)::Bool
    p = get(a.e.parts, (a.e.nat[1], "pred"), 0)
    if !(haskey(a.e.declarations, p) && isempty(declparams(a.e, a.e.declarations[p])))
        return false
    end
    function pred(v)
        return applyval(a.e, c(a, p), v)
    end
    pt = evaluate(a.e, a.e.declarations[p].ty, Scope(EMPTY, IDSUB))
    if !(rigid(a.e, peel(a.e, pt, a.x), a.nat))
        return false
    end
    return eq(a, pred(a.zero), a.zero) &&
        eq(a, pred(s(a, a.x)), a.x) &&
        eq(a, call(a, f, a.x, a.zero), a.x) &&
        eq(a, call(a, f, a.x, s(a, a.y)), pred(call(a, f, a.x, a.y)))
end
function certifiedshift(a::Arithmetic, f, op)::Bool
    two = mknat(a.e, UInt64(2))
    base = call(a, f, a.x, a.zero)
    step = call(a, f, a.x, s(a, a.y))
    if op == :shiftRight
        div = a.e.parts[(a.e.nat[1], "div")]
        return eq(a, base, a.x) && eq(a, step, call(a, div, call(a, f, a.x, a.y), two))
    end
    mul = a.e.parts[(a.e.nat[1], "mul")]
    return eq(a, base, a.x) && eq(a, step, call(a, f, call(a, mul, two, a.x), a.y))
end
function certifiedcompare(a::Arithmetic, f, op::Symbol)::Bool
    _, fid, tid = a.e.bools
    return eq(a, call(a, f, a.zero, a.zero), c(a, tid)) &&
        eq(a, call(a, f, a.zero, s(a, a.y)), c(a, op == :ble ? tid : fid)) &&
        eq(a, call(a, f, s(a, a.x), a.zero), c(a, fid)) &&
        eq(a, call(a, f, s(a, a.x), s(a, a.y)), call(a, f, a.x, a.y))
end

# Validate the entire constructor chain before expanding a literal into kernel terms.
function bytearraytype(e)
    star = mksort(e, universe!(e.universes, LSucc, ZERO))
    byte, bytes = stringpath(e, "UInt8"), stringpath(e, "ByteArray")
    samestringtype(e, primitivetype(e, byte, NOLEVELS), star)
    samestringtype(e, primitivetype(e, bytes, NOLEVELS), star)
    u = mkconst(e, byte, NOLEVELS)
    nat = naturals(e)
    ofnat = primitivetype(e, stringpath(e, "UInt8", "ofNat"), NOLEVELS)
    samestringtype(e, specialize(e, ofnat, mkvar(e, 0, nat), nat), u)
    list = bytecontainer(e, "List", u, star)
    array = bytecontainer(e, "Array", u, star)
    checkbyteconstructors(e, u, star, list, array, mkconst(e, bytes, NOLEVELS))
    return mkconst(e, bytes, NOLEVELS)
end

function bytecontainer(e, name, u, star)
    id = stringpath(e, name)
    us = Int32[ZERO]
    samestringtype(e, specialize(e, primitivetype(e, id, us), u, star), star)
    return applyval(e, mkconst(e, id, us), u)
end

function checkbyteconstructors(e, u, star, list, array, bytes)
    us = Int32[ZERO]
    nil = primitivetype(e, stringpath(e, "List", "nil"), us)
    samestringtype(e, specialize(e, nil, u, star), list)
    cons = primitivetype(e, stringpath(e, "List", "cons"), us)
    tail = specialize(e, specialize(e, cons, u, star), mkvar(e, 0, u), u)
    xs = mkvar(e, 1, list)
    samestringtype(e, specialize(e, tail, xs, list), list)
    arr = primitivetype(e, stringpath(e, "Array", "mk"), us)
    samestringtype(e, specialize(e, specialize(e, arr, u, star), xs, list), array)
    ctor = primitivetype(e, stringpath(e, "ByteArray", "mk"), NOLEVELS)
    return samestringtype(e, specialize(e, ctor, mkvar(e, 0, array), array), bytes)
end

function bytearrayvalue(e, data)
    bytearraytype(e)
    byte = mkconst(e, stringpath(e, "UInt8"), NOLEVELS)
    ofnat = mkconst(e, stringpath(e, "UInt8", "ofNat"), NOLEVELS)
    us = Int32[ZERO]
    xs = applyval(e, mkconst(e, stringpath(e, "List", "nil"), us), byte)
    cons = applyval(e, mkconst(e, stringpath(e, "List", "cons"), us), byte)
    for b in Iterators.reverse(data)
        x = applyval(e, ofnat, mknat(e, UInt64(b)))
        xs = apply(e, cons, (x, xs))
    end
    arr = apply(e, mkconst(e, stringpath(e, "Array", "mk"), us), (byte, xs))
    return applyval(e, mkconst(e, stringpath(e, "ByteArray", "mk"), NOLEVELS), arr)
end
