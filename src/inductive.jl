function spine(e::ExportEnv, v::Value)::Tuple{Value,Vector{Value}}
    v = force(e, v)
    isapp(e, v) ? (apphead(e, v), collect(arguments(e, v))) : (v, Value[])
end
applied(e::ExportEnv, head::Value, args) = apply(e, head, Value[args...])
fresh!(e::ExportEnv, counter, ty::Value) = mkvar(e, (counter[] -= 1), ty)

# Generated recursors and computation rules must agree even at proof-valued
# positions. Ordinary type conversion would erase precisely those differences.
function rigid(e::ExportEnv, a::Value, b::Value)::Bool
    a, b = force(e, a), force(e, b)
    a == b && return true
    isnat(e, a) && isnat(e, b) && return natval(e, a) == natval(e, b)
    isnat(e, a) && return iszero(natval(e, a)) && isconst(e, b) && constname(e, b) == e.nat[2]
    isnat(e, b) && return iszero(natval(e, b)) && isconst(e, a) && constname(e, a) == e.nat[2]
    rigidshape(e, a, b) && return true
    a1, b1 = rigidstep(e, a), rigidstep(e, b)
    isnone(a1) && isnone(b1) && return false
    rigid(e, isnone(a1) ? a : a1, isnone(b1) ? b : b1)
end
function rigidstep(e::ExportEnv, v::Value)::Value
    c = whnfcore(e, v)
    c == v ? unfold(e, v) : c
end
function rigidshape(e::ExportEnv, a::Value, b::Value)::Bool
    ra, rb = rec(e, a), rec(e, b)
    ra.kind == rb.kind || return false
    ra.kind == KCONST && return sameconst(e, ra, rb)
    ra.kind == KVAR && return a == b
    ra.kind == KSORT && return ueq(e.universes, ra.a, rb.a)
    ra.kind == KAPP && return rigidspine(e, a, b)
    ra.kind == KPROJ && return ra.a == rb.a && ra.b == rb.b && rigid(e, Value(ra.c), Value(rb.c))
    ra.kind == KBINDER && ra.pi == rb.pi || return false
    rigid(e, binderdom(e, a), binderdom(e, b)) || return false
    x = mkvar(e, 0, force(e, binderdom(e, a)))
    rigid(e, enter(e, a, x), enter(e, b, x))
end
function rigidspine(e::ExportEnv, a::Value, b::Value)::Bool
    nargs(e, a) == nargs(e, b) && rigidshape(e, apphead(e, a), apphead(e, b)) || return false
    all(i -> rigid(e, argument(e, a, i), argument(e, b, i)), 1:nargs(e, a))
end
# Whether any argument of the spine `v` mentions `id`. Arguments are read afresh
# because checking may grow the store.
function mentionsargs(e::ExportEnv, v::Value, id)::Bool
    for i = 1:nargs(e, v)
        mentions(e, argument(e, v, i), id) && return true
    end
    false
end
function mentions(e::ExportEnv, v::Value, id)::Bool
    v = force(e, v)
    isconst(e, v) && return constname(e, v) == id
    isapp(e, v) && return mentions(e, apphead(e, v), id) || mentionsargs(e, v, id)
    isproj(e, v) && return mentions(e, projsource(e, v), id)
    isbinder(e, v) || return false
    dom = force(e, binderdom(e, v))
    mentions(e, dom, id) || mentions(e, enter(e, v, mkvar(e, 0, dom)), id)
end
function peel(e::ExportEnv, v::Value, x::Value; pi = true)
    isbinder(e, v) && rec(e, v).pi == pi && rigid(e, binderdom(e, v), vartype(e, x)) ||
        reject("generated telescope domain mismatch")
    enter(e, v, x)
end
function telescope(e::ExportEnv, v, n, counter)
    xs = Value[]
    for _ = 1:n
        isbinder(e, v) || (v = whnf(e, v))
        isbinder(e, v) || reject("inductive telescope is too short")
        rec(e, v).pi || reject("inductive telescope is too short")
        x = fresh!(e, counter, force(e, binderdom(e, v)))
        push!(xs, x)
        v = enter(e, v, x)
    end
    xs, v
end
function familyindices(e::ExportEnv, result, family, params, ni)
    head, args = spine(e, result)
    rigid(e, head, family) && length(args) == length(params) + ni ||
        reject("wrong inductive family or index count")
    all(rigid(e, a, b) for (a, b) in zip(params, args)) || reject("nonuniform parameter")
    indices = args[length(params)+1:end]
    any(x -> mentions(e, x, constname(e, family)), indices) && reject("inductive occurrence in index")
    indices
end
function openparams(e::ExportEnv, ty, params)
    for x in params
        ty = peel(e, ty, x)
    end
    ty
end
# Universe parameter levels of a declaration, in parameter order.
paramlevels(e::ExportEnv, ps) = Int32[universe!(e.universes, LParam, p) for p in ps]
function inddecl(e::ExportEnv, d)
    d["isUnsafe"] == false || decline("unsafe inductive declaration")
    id = name(e, d["name"])
    id != 1 && !taken(e, id) || reject("duplicate declaration")
    ps = names(e, d["levelParams"])
    allunique(ps) && !(1 in ps) || reject("invalid universe parameters")
    enterparams!(e, ps)
    id, Declaration(e.paramsid, term(e, d["type"]), 0), scope(e, e.paramsid, levelsid(e, paramlevels(e, ps)))
end

function recursivefield(e, ty, id, family, params, ni, fresh)
    target = whnf(e, ty)
    binders = Value[]
    while ispi(e, target)
        mentions(e, binderdom(e, target), id) && reject("negative inductive occurrence")
        y = fresh!(e, fresh, binderdom(e, target))
        push!(binders, y)
        target = whnf(e, enter(e, target, y))
    end
    hd = headval(e, force(e, target))
    isconst(e, hd) && constname(e, hd) == id || stuckoccurrence(e, hd)
    binders, familyindices(e, target, family, params, ni)
end

# A field type in weak head normal form that mentions the type being declared
# must be an application of it. An inductive container would be a nested
# occurrence, which the export does not account for; anything else is invalid.
function stuckoccurrence(e, hd)
    isconst(e, hd) && haskey(e.families, constname(e, hd)) && decline("nested recursive field")
    reject("invalid occurrence of a datatype being declared")
end
function inductive!(e::ExportEnv, d)
    length(d["types"]) == 1 || return inductivegroup!(e, d)
    t = only(d["types"])
    t["numNested"] == 0 || return inductivegroup!(e, d)
    length(d["recs"]) == 1 || reject("expected a single recursor")
    family = singlefamily!(e, t)
    ctors = singleconstructors!(e, d, family)
    recursor = singlerecursor!(e, d, family, ctors)
    rules = singlerules!(e, family, ctors, recursor)
    installsingle!(e, family, ctors, recursor, rules)
end

function singlefamily!(e, t)
    id, decl, s = inddecl(e, t)
    names(e, t["all"]) == [id] || reject("incorrect inductive group")
    sortof(e, decl.ty, s)
    us = paramlevels(e, declparams(e, decl))
    family = mkconst(e, id, us)
    np, ni = nat(t["numParams"]), nat(t["numIndices"])
    fresh = Ref(0)
    params, indexTy = telescope(e, evaluate(e, decl.ty, s), np, fresh)
    indices, terminal = telescope(e, indexTy, ni, fresh)
    issort(e, terminal) || (terminal = whnf(e, terminal))
    issort(e, terminal) || reject("family does not return a sort")
    e.declarations[id] = decl
    (; t, id, decl, us, family, np, ni, fresh, params, indices, terminal)
end

function singleconstructors!(e, d, f)
    constructors = d["ctors"]
    nctors = length(constructors)
    ctorids = names(e, f.t["ctors"])
    ctorids == [name(e, c["name"]) for c in constructors] && allunique(ctorids) ||
        reject("constructor list mismatch")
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
    (; nctors, ctorids, nonzero, singleton, isrec, reflexive, ctorinfo)
end

function finishconstructors!(e, f, ctorinfo, isrec, reflexive)
    f.t["isRec"] == isrec || reject("incorrect recursive flag")
    f.t["isReflexive"] == reflexive || reject("incorrect reflexive flag")
    for (cid, cd, _, _, _) in ctorinfo
        e.declarations[cid] = cd
    end
end

function singleconstructor(e, f, c, i, singleton, reflexive)
    cid, cd, cs = inddecl(e, c)
    cd.paramsid == f.decl.paramsid && name(e, c["induct"]) == f.id &&
        c["cidx"] == i - 1 && c["numParams"] == f.np || reject("constructor metadata")
    sortof(e, cd.ty, cs)
    fieldTy = openparams(e, evaluate(e, cd.ty, cs), f.params)
    fields, result = telescope(e, fieldTy, nat(c["numFields"]), f.fresh)
    out = familyindices(e, result, f.family, f.params, f.ni)
    recursive, singleton, reflexive = singlefields(e, f, fields, out, singleton, reflexive)
    (cid, cd, fields, out, recursive), singleton, reflexive
end

function singlefields(e, f, fields, out, singleton, reflexive)
    recursive = Tuple{Value,Vector{Value},Vector{Value}}[]
    for x in fields
        lev = valuesort(e, vartype(e, x))
        ueq(e.universes, sortlevel(e, f.terminal), ZERO) ||
            ueq(e.universes, universe!(e.universes, LMax, lev, sortlevel(e, f.terminal)), sortlevel(e, f.terminal)) ||
            reject("constructor field universe too large")
        if mentions(e, vartype(e, x), f.id)
            binders, args = recursivefield(e, vartype(e, x), f.id, f.family, f.params, f.ni, f.fresh)
            reflexive |= !isempty(binders)
            push!(recursive, (x, binders, args))
        end
        singleton &= ueq(e.universes, lev, ZERO) || any(y -> x == force(e, y), out)
    end
    recursive, singleton, reflexive
end

function singlerecursor!(e, d, f, c)
    r = only(d["recs"])
    rid, rd, rs = inddecl(e, r)
    get(e.parts, (f.id, "rec"), 0) == rid || reject("incorrect recursor name")
    names(e, r["all"]) == [f.id] && r["numParams"] == f.np && r["numIndices"] == f.ni &&
        r["numMotives"] == 1 && r["numMinors"] == c.nctors || reject("incorrect recursor metadata")
    isk = ueq(e.universes, sortlevel(e, f.terminal), ZERO) && c.nctors == 1 && isempty(c.ctorinfo[1][3])
    r["k"] == isk || reject("incorrect K flag")
    target = singletarget(e, f, c, rd)
    sortof(e, rd.ty, rs)
    cursor = openparams(e, evaluate(e, rd.ty, rs), f.params)
    motive, major, cursor = singlemotive(e, f, cursor, target)
    minors, cursor = singleminors(e, f, c, cursor, motive)
    result = peel(e, openparams(e, cursor, f.indices), major)
    rigid(e, result, applyval(e, applied(e, motive, f.indices), major)) || reject("incorrect recursor result")
    e.declarations[rid] = rd
    prefix = Value[f.params; motive; minors]
    recursor = applied(e, mkconst(e, rid, paramlevels(e, declparams(e, rd))), prefix)
    (; r, rid, rd, rs, isk, minors, prefix, recursor)
end

function singletarget(e, f, c, rd)
    if c.nonzero || c.singleton
        params, recparams = declparams(e, f.decl), declparams(e, rd)
        length(recparams) == length(params) + 1 && @view(recparams[2:end]) == params ||
            reject("incorrect large elimination universe")
        mksort(e, first(paramlevels(e, declparams(e, rd))))
    else
        rd.paramsid == f.decl.paramsid || reject("large elimination from Prop")
        mksort(e, ZERO)
    end
end

function singlemotive(e, f, cursor, target)
    isbinder(e, cursor) || reject("missing motive")
    rec(e, cursor).pi || reject("missing motive")
    motive = fresh!(e, f.fresh, binderdom(e, cursor))
    familyAt = applied(e, applied(e, f.family, f.params), f.indices)
    major = fresh!(e, f.fresh, familyAt)
    motiveBody = openparams(e, vartype(e, motive), f.indices)
    rigid(e, peel(e, motiveBody, major), target) || reject("incorrect motive sort")
    motive, major, enter(e, cursor, motive)
end

function singleminors(e, f, c, cursor, motive)
    minors = Value[]
    for (cid, _, fields, out, recursive) in c.ctorinfo
        isbinder(e, cursor) || reject("missing minor premise")
        rec(e, cursor).pi || reject("missing minor premise")
        minor = fresh!(e, f.fresh, binderdom(e, cursor))
        push!(minors, minor)
        m = openparams(e, vartype(e, minor), fields)
        m = singlehypotheses(e, f, motive, m, recursive)
        ctor = applied(e, applied(e, mkconst(e, cid, f.us), f.params), fields)
        rigid(e, m, applyval(e, applied(e, motive, out), ctor)) || reject("incorrect minor premise result")
        cursor = enter(e, cursor, minor)
    end
    minors, cursor
end

function singlehypotheses(e, f, motive, m, recursive)
    for (x, binders, args) in recursive
        isbinder(e, m) || reject("missing induction hypothesis")
        rec(e, m).pi || reject("missing induction hypothesis")
        ih = fresh!(e, f.fresh, binderdom(e, m))
        target = openparams(e, binderdom(e, m), binders)
        rigid(e, target, applyval(e, applied(e, motive, args), applied(e, x, binders))) ||
            reject("incorrect induction hypothesis")
        m = enter(e, m, ih)
    end
    m
end

function singlerules!(e, f, c, r)
    rules = Dict{Int32,ComputationRule}()
    length(r.r["rules"]) == c.nctors || reject("missing computation rules")
    for rule in r.r["rules"]
        cid = name(e, rule["ctor"])
        i = findfirst(==(cid), c.ctorids)
        isnothing(i) && reject("invalid computation rule constructor")
        haskey(rules, cid) && reject("invalid computation rule constructor")
        _, _, fields, _, recursive = c.ctorinfo[i]
        rule["nfields"] == length(fields) || reject("incorrect rule field count")
        rhs = term(e, rule["rhs"])
        checksinglebody(e, r, fields, recursive, rhs, i)
        direct = singledirect(fields, recursive)
        rules[cid] = ComputationRule(length(fields), rhs, f.np, f.np + 1 + i, direct)
    end
    rules
end

# Check every subterm before evaluation, including discarded annotations.
function checksinglebody(e, r, fields, recursive, rhs, i)
    infer(e, rhs, r.rs)
    val = evaluate(e, rhs, r.rs)
    for arg in Iterators.flatten((r.prefix, fields))
        val = peel(e, val, arg; pi = false)
    end
    h, argv = spine(e, val)
    rigid(e, h, r.minors[i]) && length(argv) == length(fields) + length(recursive) &&
        all(rigid(e, a, b) for (a, b) in zip(argv, fields)) || reject("incorrect computation rule")
    for ((x, binders, args), hyp) in zip(recursive, @view argv[length(fields)+1:end])
        for y in binders
            hyp = peel(e, hyp, y; pi = false)
        end
        rigid(e, hyp, applyval(e, applied(e, r.recursor, args), applied(e, x, binders))) ||
            reject("incorrect recursive call in computation rule")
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
    direct
end

function installsingle!(e, f, c, r, rules)
    e.recursors[r.rid] = RecInfo(f.np, 1, f.ni, c.nctors, r.isk, rules)
    e.families[f.id] = (Int(f.np), Int(f.ni), c.ctorids)
    for (i, cid) in enumerate(c.ctorids)
        e.constructors[cid] = (f.id, Int32(f.np), Int32(length(c.ctorinfo[i][3])))
    end
    if c.nctors == 1
        e.structures[f.id] =
            StructInfo(only(c.ctorids), f.np, length(c.ctorinfo[1][3]), f.ni != 0, c.isrec, !c.nonzero && c.singleton)
    end
    installsingleprimitives!(e, f, c)
end

function installsingleprimitives!(e, f, c)
    if f.id == get(e.parts, (Int32(1), "Nat"), 0) && isempty(declparams(e, f.decl)) && f.np == f.ni == 0 &&
       c.nctors == 2 && !c.reflexive && isempty(c.ctorinfo[1][3]) && length(c.ctorinfo[2][3]) == 1 &&
       length(c.ctorinfo[2][5]) == 1 &&
       ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
       c.ctorids == [get(e.parts, (f.id, "zero"), 0), get(e.parts, (f.id, "succ"), 0)]
        e.nat = (f.id, c.ctorids[1], c.ctorids[2])
    end
    if f.id == get(e.parts, (Int32(1), "Bool"), 0) && isempty(declparams(e, f.decl)) && f.np == f.ni == 0 &&
       c.nctors == 2 && all(x -> isempty(x[3]), c.ctorinfo) &&
       ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
       c.ctorids == [get(e.parts, (f.id, "false"), 0), get(e.parts, (f.id, "true"), 0)]
        e.bools = (f.id, c.ctorids[1], c.ctorids[2])
    end
end
