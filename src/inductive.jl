function spine(e::ExportEnv, v::Value)::Tuple{Value, Vector{Value}}
    v = force(e, v)
    return isapp(e, v) ? (apphead(e, v), collect(arguments(e, v))) : (v, Value[])
end
function applied(e::ExportEnv, head::Value, args)
    return apply(e, head, Value[args...])
end
function fresh!(e::ExportEnv, counter, ty::Value)
    return mkvar(e, (counter[] -= 1), ty)
end

# Generated recursors and computation rules must agree even at proof-valued
# positions. Ordinary type conversion would erase precisely those differences.
function rigid(e::ExportEnv, a::Value, b::Value)::Bool
    a, b = force(e, a), force(e, b)
    if a == b
        return true
    end
    if isnat(e, a) || isnat(e, b)
        return rigidnat(e, a, b)
    end
    if rigidshape(e, a, b)
        return true
    end
    a1, b1 = rigidstep(e, a), rigidstep(e, b)
    if isnone(a1) && isnone(b1)
        return false
    end
    return rigid(e, isnone(a1) ? a : a1, isnone(b1) ? b : b1)
end
function rigidstep(e::ExportEnv, v::Value)::Value
    c = whnfcore(e, v)
    return c == v ? unfold(e, v) : c
end
function rigidshape(e::ExportEnv, a::Value, b::Value)::Bool
    ra, rb = rec(e, a), rec(e, b)
    if !(ra.kind == rb.kind)
        return false
    end
    if ra.kind in (KCONST, KVAR, KSORT)
        return rigidatom(e, a, b, ra, rb)
    end
    if ra.kind == KAPP
        return rigidspine(e, a, b)
    end
    if ra.kind == KPROJ
        return ra.a == rb.a && ra.b == rb.b && rigid(e, Value(ra.c), Value(rb.c))
    end
    return rigidbinder(e, a, b, ra, rb)
end
function rigidatom(e::ExportEnv, a::Value, b::Value, ra, rb)::Bool
    if ra.kind == KCONST
        return sameconst(e, ra, rb)
    end
    if ra.kind == KVAR
        return a == b
    end
    return ueq(e.universes, ra.a, rb.a)
end
function rigidbinder(e::ExportEnv, a::Value, b::Value, ra, rb)::Bool
    if !(ra.kind == KBINDER && ra.pi == rb.pi)
        return false
    end
    if !(rigid(e, binderdom(e, a), binderdom(e, b)))
        return false
    end
    x = mkvar(e, 0, force(e, binderdom(e, a)))
    return rigid(e, enter(e, a, x), enter(e, b, x))
end
function rigidnat(e::ExportEnv, a::Value, b::Value)::Bool
    if isnat(e, a) && isnat(e, b)
        return natval(e, a) == natval(e, b)
    end
    if isnat(e, a)
        return iszero(natval(e, a)) && isconst(e, b) && constname(e, b) == e.nat[2]
    end
    return iszero(natval(e, b)) && isconst(e, a) && constname(e, a) == e.nat[2]
end
function rigidspine(e::ExportEnv, a::Value, b::Value)::Bool
    if !(nargs(e, a) == nargs(e, b) && rigidshape(e, apphead(e, a), apphead(e, b)))
        return false
    end
    return all(i -> rigid(e, argument(e, a, i), argument(e, b, i)), 1:nargs(e, a))
end
# Whether any argument of the spine `v` mentions `id`. Arguments are read afresh
# because checking may grow the store.
function mentionsargs(e::ExportEnv, v::Value, id)::Bool
    for i in 1:nargs(e, v)
        if mentions(e, argument(e, v, i), id)
            return true
        end
    end
    return false
end
function mentions(e::ExportEnv, v::Value, id)::Bool
    v = force(e, v)
    if isconst(e, v)
        return constname(e, v) == id
    end
    if isapp(e, v)
        return mentions(e, apphead(e, v), id) || mentionsargs(e, v, id)
    end
    if isproj(e, v)
        return mentions(e, projsource(e, v), id)
    end
    if !(isbinder(e, v))
        return false
    end
    dom = force(e, binderdom(e, v))
    return mentions(e, dom, id) || mentions(e, enter(e, v, mkvar(e, 0, dom)), id)
end
function peel(e::ExportEnv, v::Value, x::Value; pi = true)
    if !(isbinder(e, v) && rec(e, v).pi == pi && rigid(e, binderdom(e, v), vartype(e, x)))
        reject("generated telescope domain mismatch")
    end
    return enter(e, v, x)
end
function telescope(e::ExportEnv, v, n, counter)
    xs = Value[]
    for _ in 1:n
        if !(isbinder(e, v))
            (v = whnf(e, v))
        end
        if !(isbinder(e, v))
            reject("inductive telescope is too short")
        end
        if !(rec(e, v).pi)
            reject("inductive telescope is too short")
        end
        x = fresh!(e, counter, force(e, binderdom(e, v)))
        push!(xs, x)
        v = enter(e, v, x)
    end
    return xs, v
end
function familyindices(e::ExportEnv, result, family, params, ni)
    head, args = spine(e, result)
    if !(rigid(e, head, family) && length(args) == length(params) + ni)
        reject("wrong inductive family or index count")
    end
    if !(all(rigid(e, a, b) for (a, b) in zip(params, args)))
        reject("nonuniform parameter")
    end
    indices = args[(length(params) + 1):end]
    if any(x -> mentions(e, x, constname(e, family)), indices)
        reject("inductive occurrence in index")
    end
    return indices
end
function openparams(e::ExportEnv, ty, params)
    for x in params
        ty = peel(e, ty, x)
    end
    return ty
end
# Universe parameter levels of a declaration, in parameter order.
function paramlevels(e::ExportEnv, ps)
    return Int32[universe!(e.universes, LParam, p) for p in ps]
end
function inddecl(e::ExportEnv, d)
    if !(d["isUnsafe"] == false)
        decline("unsafe inductive declaration")
    end
    id = name(e, d["name"])
    if !(id != 1 && !taken(e, id))
        reject("duplicate declaration")
    end
    ps = names(e, d["levelParams"])
    if !(allunique(ps) && !(1 in ps))
        reject("invalid universe parameters")
    end
    enterparams!(e, ps)
    return id, Declaration(e.paramsid, term(e, d["type"]), 0), scope(e, e.paramsid, levelsid(e, paramlevels(e, ps)))
end

function recursivefield(e, ty, id, family, params, ni, fresh)
    target = whnf(e, ty)
    binders = Value[]
    while ispi(e, target)
        if mentions(e, binderdom(e, target), id)
            reject("negative inductive occurrence")
        end
        y = fresh!(e, fresh, binderdom(e, target))
        push!(binders, y)
        target = whnf(e, enter(e, target, y))
    end
    hd = headval(e, force(e, target))
    if !(isconst(e, hd) && constname(e, hd) == id)
        stuckoccurrence(e, hd)
    end
    return binders, familyindices(e, target, family, params, ni)
end

# A field type in weak head normal form that mentions the type being declared
# must be an application of it. An inductive container would be a nested
# occurrence, which the export does not account for; anything else is invalid.
function stuckoccurrence(e, hd)
    if isconst(e, hd) && haskey(e.families, constname(e, hd))
        decline("nested recursive field")
    end
    return reject("invalid occurrence of a datatype being declared")
end
function inductive!(e::ExportEnv, d)
    if !(length(d["types"]) == 1)
        return inductivegroup!(e, d)
    end
    t = only(d["types"])
    if !(t["numNested"] == 0)
        return inductivegroup!(e, d)
    end
    if !(length(d["recs"]) == 1)
        reject("expected a single recursor")
    end
    family = singlefamily!(e, t)
    ctors = singleconstructors!(e, d, family)
    recursor = singlerecursor!(e, d, family, ctors)
    rules = singlerules!(e, family, ctors, recursor)
    return installsingle!(e, family, ctors, recursor, rules)
end

function singlefamily!(e, t)
    id, decl, s = inddecl(e, t)
    if !(names(e, t["all"]) == [id])
        reject("incorrect inductive group")
    end
    sortof(e, decl.ty, s)
    us = paramlevels(e, declparams(e, decl))
    family = mkconst(e, id, us)
    np, ni = nat(t["numParams"]), nat(t["numIndices"])
    fresh = Ref(0)
    params, indexTy = telescope(e, evaluate(e, decl.ty, s), np, fresh)
    indices, terminal = telescope(e, indexTy, ni, fresh)
    terminal = sortterminal(e, terminal)
    e.declarations[id] = decl
    return (; t, id, decl, us, family, np, ni, fresh, params, indices, terminal)
end

function sortterminal(e, terminal)
    if !(issort(e, terminal))
        terminal = whnf(e, terminal)
    end
    if !(issort(e, terminal))
        reject("family does not return a sort")
    end
    return terminal
end

function singleconstructors!(e, d, f)
    constructors = d["ctors"]
    nctors = length(constructors)
    ctorids = names(e, f.t["ctors"])
    checkctorlist(e, constructors, ctorids)
    one = universe!(e.universes, LSucc, ZERO)
    nonzero = ueq(e.universes, universe!(e.universes, LMax, one, sortlevel(e, f.terminal)), sortlevel(e, f.terminal))
    singleton = nctors <= 1
    isrec = false
    reflexive = false
    ctorinfo = []
    for (i, c) in enumerate(constructors)
        info, singleton, reflexive = singleconstructor(e, f, c, i, singleton, reflexive)
        isrec |= !isempty(info[5])
        push!(ctorinfo, info)
    end
    finishconstructors!(e, f, ctorinfo, isrec, reflexive)
    return (; nctors, ctorids, nonzero, singleton, isrec, reflexive, ctorinfo)
end

function checkctorlist(e, constructors, ctorids)
    if !(ctorids == [name(e, c["name"]) for c in constructors] && allunique(ctorids))
        reject("constructor list mismatch")
    end
end

function finishconstructors!(e, f, ctorinfo, isrec, reflexive)
    if !(f.t["isRec"] == isrec)
        reject("incorrect recursive flag")
    end
    if !(f.t["isReflexive"] == reflexive)
        reject("incorrect reflexive flag")
    end
    for (cid, cd, _, _, _) in ctorinfo
        e.declarations[cid] = cd
    end
end

function singleconstructor(e, f, c, i, singleton, reflexive)
    cid, cd, cs = inddecl(e, c)
    if !(cd.paramsid == f.decl.paramsid && name(e, c["induct"]) == f.id && c["cidx"] == i - 1 && c["numParams"] == f.np)
        reject("constructor metadata")
    end
    sortof(e, cd.ty, cs)
    fieldTy = openparams(e, evaluate(e, cd.ty, cs), f.params)
    fields, result = telescope(e, fieldTy, nat(c["numFields"]), f.fresh)
    out = familyindices(e, result, f.family, f.params, f.ni)
    recursive, singleton, reflexive = singlefields(e, f, fields, out, singleton, reflexive)
    return (cid, cd, fields, out, recursive), singleton, reflexive
end

function singlefields(e, f, fields, out, singleton, reflexive)
    recursive = Tuple{Value, Vector{Value}, Vector{Value}}[]
    for x in fields
        lev = valuesort(e, vartype(e, x))
        if !(ueq(e.universes, sortlevel(e, f.terminal), ZERO) ||
             ueq(e.universes, universe!(e.universes, LMax, lev, sortlevel(e, f.terminal)), sortlevel(e, f.terminal)))
            reject("constructor field universe too large")
        end
        if mentions(e, vartype(e, x), f.id)
            binders, args = recursivefield(e, vartype(e, x), f.id, f.family, f.params, f.ni, f.fresh)
            reflexive |= !isempty(binders)
            push!(recursive, (x, binders, args))
        end
        singleton &= ueq(e.universes, lev, ZERO) || any(y -> x == force(e, y), out)
    end
    return recursive, singleton, reflexive
end

function singlerecursor!(e, d, f, c)
    r = only(d["recs"])
    rid, rd, rs = inddecl(e, r)
    checksinglemetadata(e, r, rid, f, c)
    isk = checkkflag(e, r, f, c)
    target = singletarget(e, f, c, rd)
    sortof(e, rd.ty, rs)
    cursor = openparams(e, evaluate(e, rd.ty, rs), f.params)
    motive, major, cursor = singlemotive(e, f, cursor, target)
    minors, cursor = singleminors(e, f, c, cursor, motive)
    result = peel(e, openparams(e, cursor, f.indices), major)
    if !(rigid(e, result, applyval(e, applied(e, motive, f.indices), major)))
        reject("incorrect recursor result")
    end
    e.declarations[rid] = rd
    prefix = Value[f.params; motive; minors]
    recursor = applied(e, mkconst(e, rid, paramlevels(e, declparams(e, rd))), prefix)
    return (; r, rid, rd, rs, isk, minors, prefix, recursor)
end

function checkkflag(e, r, f, c)
    isk = ueq(e.universes, sortlevel(e, f.terminal), ZERO) && c.nctors == 1 && isempty(c.ctorinfo[1][3])
    if !(r["k"] == isk)
        reject("incorrect K flag")
    end
    return isk
end

function requirepi(e, v, msg)
    if !(isbinder(e, v))
        reject(msg)
    end
    if !(rec(e, v).pi)
        reject(msg)
    end
end

function checksinglemetadata(e, r, rid, f, c)
    if !(get(e.parts, (f.id, "rec"), 0) == rid)
        reject("incorrect recursor name")
    end
    ok =
        names(e, r["all"]) == [f.id] &&
        r["numParams"] == f.np &&
        r["numIndices"] == f.ni &&
        r["numMotives"] == 1 &&
        r["numMinors"] == c.nctors
    if !ok
        reject("incorrect recursor metadata")
    end
    return true
end

function singletarget(e, f, c, rd)
    if c.nonzero || c.singleton
        params, recparams = declparams(e, f.decl), declparams(e, rd)
        if !(length(recparams) == length(params) + 1 && @view(recparams[2:end]) == params)
            reject("incorrect large elimination universe")
        end
        mksort(e, first(paramlevels(e, declparams(e, rd))))
    else
        if !(rd.paramsid == f.decl.paramsid)
            reject("large elimination from Prop")
        end
        mksort(e, ZERO)
    end
end

function singlemotive(e, f, cursor, target)
    requirepi(e, cursor, "missing motive")
    motive = fresh!(e, f.fresh, binderdom(e, cursor))
    familyAt = applied(e, applied(e, f.family, f.params), f.indices)
    major = fresh!(e, f.fresh, familyAt)
    motiveBody = openparams(e, vartype(e, motive), f.indices)
    if !(rigid(e, peel(e, motiveBody, major), target))
        reject("incorrect motive sort")
    end
    return motive, major, enter(e, cursor, motive)
end

function singleminors(e, f, c, cursor, motive)
    minors = Value[]
    for (cid, _, fields, out, recursive) in c.ctorinfo
        requirepi(e, cursor, "missing minor premise")
        minor = fresh!(e, f.fresh, binderdom(e, cursor))
        push!(minors, minor)
        m = openparams(e, vartype(e, minor), fields)
        m = singlehypotheses(e, f, motive, m, recursive)
        ctor = applied(e, applied(e, mkconst(e, cid, f.us), f.params), fields)
        if !(rigid(e, m, applyval(e, applied(e, motive, out), ctor)))
            reject("incorrect minor premise result")
        end
        cursor = enter(e, cursor, minor)
    end
    return minors, cursor
end

function singlehypotheses(e, f, motive, m, recursive)
    for (x, binders, args) in recursive
        requirepi(e, m, "missing induction hypothesis")
        ih = fresh!(e, f.fresh, binderdom(e, m))
        target = openparams(e, binderdom(e, m), binders)
        if !(rigid(e, target, applyval(e, applied(e, motive, args), applied(e, x, binders))))
            reject("incorrect induction hypothesis")
        end
        m = enter(e, m, ih)
    end
    return m
end

function singlerules!(e, f, c, r)
    rules = Dict{Int32, ComputationRule}()
    if !(length(r.r["rules"]) == c.nctors)
        reject("missing computation rules")
    end
    for rule in r.r["rules"]
        cid = name(e, rule["ctor"])
        i = ruleindex(c, cid, rules)
        _, _, fields, _, recursive = c.ctorinfo[i]
        if !(rule["nfields"] == length(fields))
            reject("incorrect rule field count")
        end
        rhs = term(e, rule["rhs"])
        checksinglebody(e, r, fields, recursive, rhs, i)
        rules[cid] = ComputationRule(length(fields), rhs, f.np, f.np + 1 + i, singledirect(fields, recursive))
    end
    return rules
end

function ruleindex(c, cid, rules)
    i = findfirst(==(cid), c.ctorids)
    if isnothing(i)
        reject("invalid computation rule constructor")
    end
    if haskey(rules, cid)
        reject("invalid computation rule constructor")
    end
    return i
end

# Check every subterm before evaluation, including discarded annotations.
function checksinglebody(e, r, fields, recursive, rhs, i)
    infer(e, rhs, r.rs)
    val = evaluate(e, rhs, r.rs)
    for arg in Iterators.flatten((r.prefix, fields))
        val = peel(e, val, arg; pi = false)
    end
    h, argv = spine(e, val)
    if !(rigid(e, h, r.minors[i]) &&
         length(argv) == length(fields) + length(recursive) &&
         all(rigid(e, a, b) for (a, b) in zip(argv, fields)))
        reject("incorrect computation rule")
    end
    return checkrecursivecalls(e, r, recursive, @view argv[(length(fields) + 1):end])
end

function checkrecursivecalls(e, r, recursive, hyps)
    for ((x, binders, args), hyp) in zip(recursive, hyps)
        for y in binders
            hyp = peel(e, hyp, y; pi = false)
        end
        if !(rigid(e, hyp, applyval(e, applied(e, r.recursor, args), applied(e, x, binders))))
            reject("incorrect recursive call in computation rule")
        end
    end
end

function singledirect(fields, recursive)
    direct = Int[]
    for (x, binders, recindices) in recursive
        field = findfirst(y -> y == x, fields)
        if !isempty(binders) || !isempty(recindices) || isnothing(field)
            direct = nothing
            break
        end
        push!(direct, field)
    end
    return direct
end

function installsingle!(e, f, c, r, rules)
    e.recursors[r.rid] = RecInfo(f.np, 1, f.ni, c.nctors, r.isk, rules)
    e.families[f.id] = (Int(f.np), Int(f.ni), c.ctorids)
    for (i, cid) in enumerate(c.ctorids)
        e.constructors[cid] = (f.id, Int32(f.np), Int32(length(c.ctorinfo[i][3])))
    end
    if c.nctors == 1
        e.structures[f.id] =
            StructInfo(only(c.ctorids), f.np, length(c.ctorinfo[1][3]), f.ni != 0, c.isrec, (!c.nonzero && c.singleton))
    end
    return installsingleprimitives!(e, f, c)
end

function installsingleprimitives!(e, f, c)
    if isnatshape(e, f, c)
        e.nat = (f.id, c.ctorids[1], c.ctorids[2])
    end
    if isboolshape(e, f, c)
        e.bools = (f.id, c.ctorids[1], c.ctorids[2])
    end
end

function isnatshape(e, f, c)
    return f.id == get(e.parts, (Int32(1), "Nat"), 0) &&
           isempty(declparams(e, f.decl)) &&
           f.np == f.ni == 0 &&
           c.nctors == 2 &&
           !c.reflexive &&
           isempty(c.ctorinfo[1][3]) &&
           length(c.ctorinfo[2][3]) == 1 &&
           length(c.ctorinfo[2][5]) == 1 &&
           ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
           c.ctorids == [get(e.parts, (f.id, "zero"), 0), get(e.parts, (f.id, "succ"), 0)]
end

function isboolshape(e, f, c)
    return f.id == get(e.parts, (Int32(1), "Bool"), 0) &&
           isempty(declparams(e, f.decl)) &&
           f.np == f.ni == 0 &&
           c.nctors == 2 &&
           all(x -> isempty(x[3]), c.ctorinfo) &&
           ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
           c.ctorids == [get(e.parts, (f.id, "false"), 0), get(e.parts, (f.id, "true"), 0)]
end
