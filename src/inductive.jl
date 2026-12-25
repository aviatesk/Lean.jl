function spine(e::ExportEnv, v::Value)::Tuple{Value, Vector{Value}}
    return isapp(e, v) ? (apphead(e, v), collect(arguments(e, v))) : (v, Value[])
end
function applied(e::ExportEnv, head::Value, args)
    return apply(e, head, Value[x for x in args])
end
function fresh!(e::ExportEnv, counter, ty::Value)
    return mkvar(e, (counter[] -= 1), ty)
end

# Generated recursors and computation rules must agree even at proof-valued
# positions. Ordinary type conversion would erase precisely those differences.
function rigid(e::ExportEnv, a::Value, b::Value)::Bool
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
    x = mkvar(e, 0, binderdom(e, a))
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
    for i in 1:nargs(e, a)
        if !rigid(e, argument(e, a, i), argument(e, b, i))
            return false
        end
    end
    return true
end
# Whether any argument of the spine `v` mentions `id`. Arguments are read afresh
# because checking may grow the store.
function mentionsargs(e::ExportEnv, v::Value, id, seen)::Bool
    for i in 1:nargs(e, v)
        if mentions(e, argument(e, v, i), id, seen)
            return true
        end
    end
    return false
end
function mentions(e::ExportEnv, v::Value, id)::Bool

    if isconst(e, v)
        return constname(e, v) == id
    end
    if !(isapp(e, v) || isproj(e, v) || isbinder(e, v))
        return false
    end
    return mentionsnode(e, v, id, Set{Value}((v,)))
end

# Each reachable value needs visiting only once for a fixed constant name.
function mentions(e::ExportEnv, v::Value, id, seen)::Bool
    if v in seen
        return false
    end
    push!(seen, v)
    return mentionsnode(e, v, id, seen)
end
function mentionsnode(e::ExportEnv, v::Value, id, seen)::Bool
    if isconst(e, v)
        return constname(e, v) == id
    end
    if isapp(e, v)
        return mentions(e, apphead(e, v), id, seen) || mentionsargs(e, v, id, seen)
    end
    if isproj(e, v)
        return mentions(e, projsource(e, v), id, seen)
    end
    if !(isbinder(e, v))
        return false
    end
    dom = binderdom(e, v)
    return mentions(e, dom, id, seen) || mentions(e, enter(e, v, mkvar(e, 0, dom)), id, seen)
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
        x = fresh!(e, counter, binderdom(e, v))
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
# Group records are untyped JSON. The first branch keeps the expected type free of dynamic dispatch;
# the answer is `x == y` for every input.
@inline matches(x, y::Int) = x isa Int ? x == y : x == y
@inline matches(x, y::Bool) = x isa Bool ? x == y : x == y

# Whether every item of a short list is distinct, without allocating a set.
function distinct(xs)
    for i in eachindex(xs), j in firstindex(xs):(i - 1)
        if xs[i] == xs[j]
            return false
        end
    end
    return true
end

# Whether a list of export names is exactly one kernel name.
function singlename(e, xs, id::Int32)
    return length(xs) == 1 && name(e, first(xs)) == id
end

function inddecl(e::ExportEnv, d::Dict{String, Any})
    if !matches(d["isUnsafe"], false)
        decline("unsafe inductive declaration")
    end
    id = name(e, d["name"])
    if taken(e, id)
        reject("duplicate declaration")
    end
    ps = names(e, d["levelParams"])
    if !(distinct(ps) && !(1 in ps))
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
    hd = headval(e, target)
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
function inductive!(e::ExportEnv, d::Dict{String, Any})
    types = d["types"]::Vector{Any}
    if !(length(types) == 1)
        return inductivegroup!(e, d)
    end
    t = only(types)::Dict{String, Any}
    if !matches(t["numNested"], 0)
        return inductivegroup!(e, d)
    end
    recs = d["recs"]::Vector{Any}
    if !(length(recs) == 1)
        reject("expected a single recursor")
    end
    family = singlefamily!(e, t)
    ctors = singleconstructors!(e, d, family)
    recursor = singlerecursor!(e, only(recs)::Dict{String, Any}, family, ctors)
    rules = singlerules!(e, family, ctors, recursor)
    return installsingle!(e, family, ctors, recursor, rules)
end

function singlefamily!(e, t)
    id, decl, s = inddecl(e, t)
    if !(singlename(e, t["all"], id))
        reject("incorrect inductive group")
    end
    sortof(e, decl.ty, s)
    us = paramlevels(e, declparams(e, decl))
    lvls = levelsid(e, us)
    family = mkconst(e, id, lvls)
    np, ni = nat(t["numParams"]), nat(t["numIndices"])
    fresh = Ref(0)
    params, indexTy = telescope(e, evaluate(e, decl.ty, s), np, fresh)
    indices, terminal = telescope(e, indexTy, ni, fresh)
    terminal = sortterminal(e, terminal)
    e.declarations[id] = decl
    return (; t, id, decl, s, us, lvls, family, np, ni, fresh, params, indices, terminal)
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

# A checked constructor. `domains` and `result` are the syntax of its field domains and of the type below
# them; `domains` is short when the type needs reduction to show its binders.
struct Constructor
    id::Int32
    decl::Declaration
    domains::Vector{Int32}
    result::Int32
    fields::Vector{Value}
    indices::Vector{Value}
    recursive::Vector{Tuple{Value, Vector{Value}, Vector{Value}}}
end

function singleconstructors!(e, d, f)
    constructors = d["ctors"]::Vector{Any}
    nctors = length(constructors)
    ctorids = names(e, f.t["ctors"])
    checkctorlist(e, constructors, ctorids)
    one = universe!(e.universes, LSucc, ZERO)
    nonzero = ueq(e.universes, universe!(e.universes, LMax, one, sortlevel(e, f.terminal)), sortlevel(e, f.terminal))
    singleton = nctors <= 1
    isrec = false
    reflexive = false
    ctorinfo = Constructor[]
    for (i, c) in enumerate(constructors)
        info, singleton, reflexive = singleconstructor(e, f, c::Dict{String, Any}, i, singleton, reflexive)
        isrec |= !isempty(info.recursive)
        push!(ctorinfo, info)
    end
    finishconstructors!(e, f, ctorinfo, isrec, reflexive)
    return (; nctors, ctorids, nonzero, singleton, isrec, reflexive, ctorinfo)
end

function checkctorlist(e, constructors, ctorids)
    given = Int32[name(e, (c::Dict{String, Any})["name"]) for c in constructors]
    return if !(ctorids == given && distinct(ctorids))
        reject("constructor list mismatch")
    end
end

function finishconstructors!(e, f, ctorinfo, isrec, reflexive)
    if !matches(f.t["isRec"], isrec)
        reject("incorrect recursive flag")
    end
    if e.renovation
        checkfeatures(f.t, ueq(e.universes, sortlevel(e, f.terminal), ZERO), isrec)
    elseif !matches(f.t["isReflexive"], reflexive)
        reject("incorrect reflexive flag")
    end
    for c in ctorinfo
        e.declarations[c.id] = c.decl
    end
    return
end

function singleconstructor(e, f, c, i, singleton, reflexive)
    cid, cd, cs = constructorinddecl(e, c, f)
    valid = cd.paramsid == f.decl.paramsid && name(e, c["induct"]) == f.id
    if !(valid && matches(c["cidx"], i - 1) && matches(c["numParams"], Int(f.np)))
        reject("constructor metadata")
    end
    sortof(e, cd.ty, cs)
    fieldTy = openparams(e, evaluate(e, cd.ty, cs), f.params)
    nf = Int(nat(c["numFields"]))
    fields, result = telescope(e, fieldTy, nf, f.fresh)
    out = familyindices(e, result, f.family, f.params, f.ni)
    domains, below = fieldsyntax(e, cd.ty, Int(f.np), nf)
    recursive, singleton, reflexive = singlefields(e, f, fields, domains, out, singleton, reflexive)
    return Constructor(cid, cd, domains, below, fields, out, recursive), singleton, reflexive
end

# A constructor of the group has the family's universe parameters, so its checks and scope are the
# family's. Any other parameter list is checked as a declaration, and then rejected as a mismatch.
function constructorinddecl(e, c, f)
    if !matches(c["isUnsafe"], false)
        return inddecl(e, c)
    end
    id = name(e, c["name"])
    if taken(e, id)
        reject("duplicate declaration")
    end
    if !(names(e, c["levelParams"]) == declparams(e, f.decl))
        return inddecl(e, c)
    end
    return id, Declaration(f.decl.paramsid, term(e, c["type"]), 0), f.s
end

function fieldsyntax(e, ty::Int32, np::Int, nf::Int)
    domains = Int32[]
    for i in 1:(np + nf)
        n = termnode(e, ty)
        if n.tag != Pi
            break
        end
        if i > np
            push!(domains, n.a)
        end
        ty = n.b
    end
    return domains, ty
end

# Nodes a syntax scan visits before it answers that the constant may occur.
const SCAN_FUEL = 1024

# Whether a value of this syntax may mention `id`. No earlier declaration refers to a constant of the
# group being declared, so only syntax naming it can produce a value that does.
maymention(e, t::Int32, id::Int32)::Bool = scanfor(e, t, id, SCAN_FUEL) < 0

# The fuel left after a scan without an occurrence, or a negative number.
function scanfor(e, t::Int32, id::Int32, fuel::Int)::Int
    n = termnode(e, t)
    tag = n.tag
    if tag == ConstTerm
        return n.a == id ? -1 : fuel
    end
    if tag == Bound || tag == SortTerm || tag == NatLit || tag == StrLit
        return fuel
    end
    if fuel <= 0 || !(tag == App || tag == Pi || tag == Lam)
        return -1
    end
    rest = scanfor(e, n.a, id, fuel - 1)
    return rest < 0 ? rest : scanfor(e, n.b, id, rest)
end

function singlefields(e, f, fields, domains, out, singleton, reflexive)
    recursive = Tuple{Value, Vector{Value}, Vector{Value}}[]
    for (j, x) in enumerate(fields)
        lev = valuesort(e, vartype(e, x))
        checkfieldlevel(e, f, lev)
        if (j > length(domains) || maymention(e, domains[j], f.id)) && mentions(e, vartype(e, x), f.id)
            binders, args = recursivefield(e, vartype(e, x), f.id, f.family, f.params, f.ni, f.fresh)
            reflexive |= !isempty(binders)
            push!(recursive, (x, binders, args))
        end
        singleton &= ueq(e.universes, lev, ZERO) || any(y -> x == y, out)
    end
    return recursive, singleton, reflexive
end

function checkfieldlevel(e, f, lev)
    level = sortlevel(e, f.terminal)
    imp = e.renovation ? f.t["isImpredicative"]::Bool : ueq(e.universes, level, ZERO)
    if !imp && !ueq(e.universes, universe!(e.universes, LMax, lev, level), level)
        reject("constructor field universe too large")
    end
    return
end

# The recursor is accepted at once when its syntax is the expected one. Otherwise its type and rules are
# compared as values, which also admits forms that reduce to the expected ones.
function singlerecursor!(e, r, f, c)
    rid, rd, rs = recursorinddecl(e, r, f)
    checksinglemetadata(e, r, rid, f, c)
    isk = checkkflag(e, r, f, c)
    level = singletarget(e, f, c, rd)
    syntax = recursorsyntax(e, f, c, rid, rd)
    values = rectypematches(e, syntax, rd.ty, level) ? nothing : recursorvalues(e, f, c, rid, rd, rs, level)
    e.declarations[rid] = rd
    return (; r, rid, rd, rs, isk, level, syntax, values)
end

# A recursor of the group usually has the family's universe parameters; its scope is then the family's.
function recursorinddecl(e, r, f)
    if !matches(r["isUnsafe"], false)
        return inddecl(e, r)
    end
    id = name(e, r["name"])
    if taken(e, id)
        reject("duplicate declaration")
    end
    ps = names(e, r["levelParams"])
    if !(distinct(ps) && !(1 in ps))
        reject("invalid universe parameters")
    end
    if !(ps == declparams(e, f.decl))
        return inddecl(e, r)
    end
    return id, Declaration(f.decl.paramsid, term(e, r["type"]), 0), f.s
end

# Check the recursor type as a value, and return what its rules are compared against.
function recursorvalues(e, f, c, rid, rd, rs, level)
    sortof(e, rd.ty, rs)
    cursor = openparams(e, evaluate(e, rd.ty, rs), f.params)
    motive, major, cursor = singlemotive(e, f, cursor, mksort(e, level))
    minors, cursor = singleminors(e, f, c, cursor, motive)
    result = peel(e, openparams(e, cursor, f.indices), major)
    if !(rigid(e, result, applyval(e, applied(e, motive, f.indices), major)))
        reject("incorrect recursor result")
    end
    prefix = Value[f.params; motive; minors]
    recursor = applied(e, mkconst(e, rid, paramlevels(e, declparams(e, rd))), prefix)
    return (; rs, minors, prefix, recursor)
end

function checkkflag(e, r, f, c)
    isk = ueq(e.universes, sortlevel(e, f.terminal), ZERO) && c.nctors == 1 && isempty(c.ctorinfo[1].fields)
    if e.renovation
        t = f.t
        claimed = t["isK"]::Bool
        if claimed && !isk
            reject("invalid K target")
        end
        isk = claimed
        eligible = c.nonzero || c.nctors == 0 || isk || t["hasEta"]::Bool
        if t["hasLargeElim"]::Bool && !eligible
            reject("invalid large elimination")
        end
    end
    if !matches(r["k"], isk)
        reject("incorrect K flag")
    end
    return isk
end

function requirepi(e, v, msg)
    if !(isbinder(e, v))
        reject(msg)
    end
    return if !(rec(e, v).pi)
        reject(msg)
    end
end

function checksinglemetadata(e, r, rid, f, c)
    if !(get(e.parts, (f.id, "rec"), 0) == rid)
        reject("incorrect recursor name")
    end
    ok =
        singlename(e, r["all"], f.id) &&
        matches(r["numParams"], Int(f.np)) &&
        matches(r["numIndices"], Int(f.ni)) &&
        matches(r["numMotives"], 1) &&
        matches(r["numMinors"], c.nctors)
    if !ok
        reject("incorrect recursor metadata")
    end
    return true
end

# The level of the sort the motive returns.
function singletarget(e, f, c, rd)::Int32
    large = e.renovation ? f.t["hasLargeElim"]::Bool : (c.nonzero || c.singleton)
    if !large
        if !(rd.paramsid == f.decl.paramsid)
            reject("large elimination from Prop")
        end
        return ZERO
    end
    params, recparams = declparams(e, f.decl), declparams(e, rd)
    if !(length(recparams) == length(params) + 1 && @view(recparams[2:end]) == params)
        reject("incorrect large elimination universe")
    end
    return first(paramlevels(e, recparams))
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
    for ctorinfo in c.ctorinfo
        requirepi(e, cursor, "missing minor premise")
        minor = fresh!(e, f.fresh, binderdom(e, cursor))
        push!(minors, minor)
        m = openparams(e, vartype(e, minor), ctorinfo.fields)
        m = singlehypotheses(e, f, motive, m, ctorinfo.recursive)
        ctor = applied(e, applied(e, mkconst(e, ctorinfo.id, f.lvls), f.params), ctorinfo.fields)
        if !(rigid(e, m, applyval(e, applied(e, motive, ctorinfo.indices), ctor)))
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
    given = r.r["rules"]::Vector{Any}
    if length(given) != ((e.renovation && !f.t["hasLargeElim"]::Bool) ? 0 : c.nctors)
        reject("missing computation rules")
    end
    values = r.values
    nf = Int(f.np)
    for rule in given
        cid, i, ctor = ruleentry(e, c, rule, rules)
        rhs = term(e, rule["rhs"])
        values = singlerulebody!(e, f, c, r, ctor, rhs, i, values)
        direct = singledirect(ctor.fields, ctor.recursive)
        rules[cid] = ComputationRule(length(ctor.fields), rhs, nf, nf + 1 + i, direct)
    end
    return rules
end

function ruleentry(e, c, rule, rules)
    if !(rule isa Dict{String, Any})
        reject("invalid computation rule")
    end
    cid = name(e, rule["ctor"])
    i = ruleindex(c, cid, rules)
    ctor = c.ctorinfo[i]
    if !matches(rule["nfields"], length(ctor.fields))
        reject("incorrect rule field count")
    end
    return cid, i, ctor
end

# The body of rule `i`: of the expected syntax, or checked as a value against the recursor's.
function singlerulebody!(e, f, c, r, ctor, rhs, i, values)
    if isnothing(values) && rulematches(e, r.syntax, rhs, r.rd.ty, i - 1)
        return values
    end
    values = isnothing(values) ? recursorvalues(e, f, c, r.rid, r.rd, r.rs, r.level) : values
    checksinglebody(e, values, ctor.fields, ctor.recursive, rhs, i)
    return values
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
    if !(
            rigid(e, h, r.minors[i]) &&
                length(argv) == length(fields) + length(recursive) &&
                all(rigid(e, a, b) for (a, b) in zip(argv, fields))
        )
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
    return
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
    for ctor in c.ctorinfo
        e.constructors[ctor.id] = (f.id, Int32(f.np), Int32(length(ctor.fields)))
    end
    if c.nctors == 1
        proofeta = !c.nonzero && c.singleton
        e.structures[f.id] = structureinfo(e, f.t, only(c.ctorids), length(c.ctorinfo[1].fields), proofeta)
    end
    return installsingleprimitives!(e, f, c)
end

function installsingleprimitives!(e, f, c)
    if isnatshape(e, f, c)
        e.nat = (f.id, c.ctorids[1], c.ctorids[2])
    end
    return if isboolshape(e, f, c)
        e.bools = (f.id, c.ctorids[1], c.ctorids[2])
    end
end

function isnatshape(e, f, c)
    return f.id == get(e.parts, (Int32(1), "Nat"), 0) &&
        isempty(declparams(e, f.decl)) &&
        f.np == f.ni == 0 &&
        c.nctors == 2 &&
        !c.reflexive &&
        isempty(c.ctorinfo[1].fields) &&
        length(c.ctorinfo[2].fields) == 1 &&
        length(c.ctorinfo[2].recursive) == 1 &&
        ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
        c.ctorids == [get(e.parts, (f.id, "zero"), 0), get(e.parts, (f.id, "succ"), 0)]
end

function isboolshape(e, f, c)
    return f.id == get(e.parts, (Int32(1), "Bool"), 0) &&
        isempty(declparams(e, f.decl)) &&
        f.np == f.ni == 0 &&
        c.nctors == 2 &&
        all(x -> isempty(x.fields), c.ctorinfo) &&
        ueq(e.universes, sortlevel(e, f.terminal), universe!(e.universes, LSucc, ZERO)) &&
        c.ctorids == [get(e.parts, (f.id, "false"), 0), get(e.parts, (f.id, "true"), 0)]
end

# Feature flags grant permissions. A family can opt out even when eligible.
function checkfeatures(t, zero, recursive)
    for key in ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim", "isRec")
        if !(t[key] isa Bool)
            reject("expected Boolean inductive flag")
        end
    end
    imp = t["isImpredicative"]::Bool
    if imp && (!zero || t["hasLargeElim"]::Bool)
        reject("invalid impredicative family")
    end
    projections = t["hasProjections"]::Bool
    if projections && !(!imp && length(t["ctors"]) == 1 && matches(t["numIndices"], 0))
        reject("invalid projections")
    end
    if t["hasEta"]::Bool && (!projections || recursive)
        reject("invalid eta")
    end
    return
end

function structureinfo(e, t, ctor, fields, proofeta)
    indexed = !matches(t["numIndices"], 0)
    recursive = matches(t["isRec"], true)
    projections = e.renovation ? t["hasProjections"]::Bool : !indexed
    eta = e.renovation ? t["hasEta"]::Bool : (projections && !recursive)
    np = Int(nat(t["numParams"]))
    return StructInfo(ctor, np, fields, indexed, recursive, proofeta, projections, eta)
end
