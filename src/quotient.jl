# Match the four primitive signatures against their mathematical telescopes.
# Fresh locals have identity, so dependent codomains must use the right binder.
function quotient!(e::ExportEnv, d)
    kind = d["kind"]
    kind in ("type", "ctor", "lift", "ind") || reject("unknown quotient kind")
    qid = get(e.parts, (Int32(1), "Quot"), 0)
    label = kind == "ctor" ? "mk" : kind
    expected = kind == "type" ? qid : get(e.parts, (qid, label), 0)
    id = name(e, d["name"])
    id == expected && !taken(e, id) || reject("incorrect quotient name")
    ps = names(e, d["levelParams"])
    length(ps) == (kind == "lift" ? 2 : 1) && allunique(ps) && !(1 in ps) ||
        reject("incorrect quotient universe parameters")
    us = paramlevels(e, ps)
    expr = quotientsignature(e, d, kind, qid, ps, us)
    e.declarations[id] = Declaration(e.paramsid, expr, 0)
    e.quot[kind] = id
    kind == "ctor" && (e.quotmk = id)
    kind == "lift" && (e.quotlift = id)
    kind == "ind" && (e.quotind = id)
end

quotientsame(e, a, b) = rigid(e, a, b) || reject("incorrect quotient signature")
function quotientbinder(e, t, dom)
    var = mkvar(e, 0, dom)
    var, peel(e, t, var)
end
function quotientlocal(e, cur, message)
    isbinder(e, cur) || reject(message)
    rec(e, cur).pi || reject(message)
    mkvar(e, 0, force(e, binderdom(e, cur)))
end

# Only the validated equality inductive with refl : Eq A a a can
# discharge the relation-respect hypothesis for Quot.lift.
function quotientequality(e, u, prop)
    eq = get(e.parts, (Int32(1), "Eq"), 0)
    st = get(e.structures, eq, nothing)
    isnothing(st) && reject("missing standard equality")
    st.indexed && st.nfields == 0 && st.nparams == 2 &&
        st.ctor == get(e.parts, (eq, "refl"), 0) || reject("missing standard equality")
    ed = e.declarations[eq]
    length(declparams(e, ed)) == 1 || reject("invalid equality universes")
    eqty = evaluate(e, ed.ty, scope(e, ed.paramsid, levelsid(e, Int32[u])))
    A, eqty = quotientbinder(e, eqty, mksort(e, u))
    x, eqty = quotientbinder(e, eqty, A)
    _, eqty = quotientbinder(e, eqty, A)
    quotientsame(e, eqty, prop)
    cd = e.declarations[st.ctor]
    cty = evaluate(e, cd.ty, scope(e, cd.paramsid, levelsid(e, Int32[u])))
    quotientsame(e, peel(e, peel(e, cty, A), x), applied(e, mkconst(e, eq, Int32[u]), (A, x, x)))
    eq
end

function quotientsignature(e, d, kind, qid, ps, us)
    u = us[1]
    prop = mksort(e, ZERO)
    eq = quotientequality(e, u, prop)
    kind == "type" || haskey(e.quot, "type") || reject("missing Quot")
    kind in ("type", "ctor") || haskey(e.quot, "ctor") || reject("missing Quot.mk")
    enterparams!(e, ps)
    s = scope(e, e.paramsid, levelsid(e, us))
    expr = term(e, d["type"])
    sortof(e, expr, s)
    A, cur = quotientbinder(e, evaluate(e, expr, s), mksort(e, u))
    r = quotientlocal(e, cur, "missing quotient relation")
    _, rel = quotientbinder(e, vartype(e, r), A)
    _, rel = quotientbinder(e, rel, A)
    quotientsame(e, rel, prop)
    cur = enter(e, cur, r)
    q = applied(e, mkconst(e, qid, Int32[u]), (A, r))
    quotientresult(e, kind, cur, A, r, q, us, prop, eq)
    expr
end

function quotientresult(e, kind, cur, A, r, q, us, prop, eq)
    if kind == "type"
        u = us[1]
        lifted = universe!(e.universes, LMax, universe!(e.universes, LSucc, ZERO), u)
        rigid(e, cur, mksort(e, u)) || quotientsame(e, cur, mksort(e, lifted))
    elseif kind == "ctor"
        _, cur = quotientbinder(e, cur, A)
        quotientsame(e, cur, q)
    elseif kind == "lift"
        quotientlift(e, cur, A, r, q, us[2], eq)
    else
        quotientind(e, cur, A, r, q, us[1], prop)
    end
end

function quotientlift(e, cur, A, r, q, v, eq)
    B, cur = quotientbinder(e, cur, mksort(e, v))
    f = quotientlocal(e, cur, "missing quotient function")
    _, cod = quotientbinder(e, vartype(e, f), A)
    quotientsame(e, cod, B)
    cur = enter(e, cur, f)
    h = quotientlocal(e, cur, "missing quotient compatibility proof")
    a, hTy = quotientbinder(e, vartype(e, h), A)
    b, hTy = quotientbinder(e, hTy, A)
    _, hTy = quotientbinder(e, hTy, applied(e, r, (a, b)))
    quotientsame(e, hTy, applied(e, mkconst(e, eq, Int32[v]), (B, applyval(e, f, a), applyval(e, f, b))))
    _, cur = quotientbinder(e, enter(e, cur, h), q)
    quotientsame(e, cur, B)
end

function quotientind(e, cur, A, r, q, u, prop)
    p = quotientlocal(e, cur, "missing quotient motive")
    _, cod = quotientbinder(e, vartype(e, p), q)
    quotientsame(e, cod, prop)
    cur = enter(e, cur, p)
    h = quotientlocal(e, cur, "missing quotient minor premise")
    a, result = quotientbinder(e, vartype(e, h), A)
    quotientsame(e, result, applyval(e, p, applied(e, mkconst(e, e.quot["ctor"], Int32[u]), (A, r, a))))
    x, result = quotientbinder(e, enter(e, cur, h), q)
    quotientsame(e, result, applyval(e, p, x))
end
