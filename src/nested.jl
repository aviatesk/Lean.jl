# A constructor field whose type, after `binders`, is an application of the
# datatype `target` to `indices`. The recursor takes one hypothesis for it.
struct RecursiveField
    target::Int
    field::Value
    binders::Vector{Value}
    indices::Vector{Value}
end

struct RecursorMinor
    ctor::Value
    ctorid::Int32
    ctorparams::Int
    fields::Vector{Value}
    indices::Vector{Value}
    recursive::Vector{RecursiveField}
    # Some field is a function type that mentions a datatype being declared.
    reflexive::Bool
end

# Whether `ty` is headed by a datatype being declared or by a checked inductive.
function nestedhead(e::ExportEnv, ty::Value, ids)::Bool
    hd = headval(e, force(e, ty))
    return isconst(e, hd) && (constname(e, hd) in ids || haskey(e.families, constname(e, hd)))
end

# Open the function binders of a recursive field. Like the kernel's positivity
# check, reduce the field to weak head normal form only when it is neither a
# function type nor an application of an inductive type; a stuck occurrence is
# invalid.
function recursiveleaf!(e::ExportEnv, ty::Value, ids, fresh)
    binders = Value[]
    while true
        if ispi(e, ty)
            ty = openrecursivebinder!(e, ty, ids, fresh, binders)
        elseif nestedhead(e, ty, ids)
            return binders, ty
        else
            ty = whnfnested(e, ty, ids)
        end
    end
end

function openrecursivebinder!(e::ExportEnv, ty::Value, ids, fresh, binders)
    dom = binderdom(e, ty)
    if any(id -> mentions(e, dom, id), ids)
        reject("negative inductive occurrence")
    end
    y = fresh!(e, fresh, dom)
    push!(binders, y)
    return enter(e, ty, y)
end

function whnfnested(e::ExportEnv, ty::Value, ids)
    ty = whnf(e, ty)
    if !(ispi(e, ty) || nestedhead(e, ty, ids))
        reject("invalid occurrence of a datatype being declared")
    end
    return ty
end

# Find a known family or register a checked container specialization. The
# arguments of a container beyond its parameters are the indices of the
# auxiliary type.
function nestedtarget!(e::ExportEnv, ty::Value, g, c, outerfamilies)
    hd, as = spine(e, ty)
    target = isconst(e, hd) ? findfirst(==(constname(e, hd)), c.ids) : nothing
    if !isnothing(target)
        return target, mutualindices(e, ty, g.families[target], g.indices[target], c.ids)
    end
    return nestedcontainer!(e, hd, as, g, c, outerfamilies)
end

function nestedcontainer!(e::ExportEnv, hd, as, g, c, outerfamilies)
    np, ni, _ = e.families[constname(e, hd)]
    if !(length(as) == np + ni)
        decline("partially applied nested container")
    end
    args = as[(np + 1):end]
    if any(a -> any(id -> mentions(e, a, id), c.ids), args)
        reject("mutual inductive occurrence in index")
    end
    params = as[1:np]
    key = applied(e, hd, params)
    families = g.families::Vector{Value}
    target = findfirst(v -> rigid(e, key, v), families)
    if !(isnothing(target))
        return target, args
    end
    return addnestedcontainer!(e, key, hd, params, g, c, outerfamilies), args
end

function addnestedcontainer!(e, key, hd, params, g, c, outerfamilies)
    _, ni, children = e.families[constname(e, hd)]
    if !(all(a -> containerparameter(e, a, c.outer, outerfamilies, c.ids), params))
        decline("open nested container parameter")
    end
    push!(g.families, key)
    push!(g.ctorlists, children)
    push!(g.indices, containerindices(e, hd, params, ni, c.fresh))
    target = length(g.families)
    if !(target <= c.naux + length(c.ids))
        reject("too few nested auxiliaries")
    end
    return target
end

# The index variables of a container specialization.
function containerindices(e, hd, params, ni, fresh)
    d = e.declarations[constname(e, hd)]
    cur = evaluate(e, d.ty, scope(e, d.paramsid, constlevels(e, hd)))
    return first(telescope(e, entercontainerparams(e, cur, params), ni, fresh))
end

function nestedfields!(e, cur, index, g, c, outerfamilies)
    fields, recursive, reflexive = Value[], RecursiveField[], false
    while ispi(e, cur)
        ty = binderdom(e, cur)
        x = fresh!(e, c.fresh, ty)
        push!(fields, x)
        if index <= length(c.ids) && !g.zero
            nestedfieldlevel(e, ty, g.sorts[index])
        end
        if any(fid -> mentions(e, ty, fid), c.ids)
            reflexive |= ispi(e, ty)
            binders, leaf = recursiveleaf!(e, ty, c.ids, c.fresh)
            target, args = nestedtarget!(e, leaf, g, c, outerfamilies)
            push!(recursive, RecursiveField(target, x, binders, args))
        end
        cur = enter(e, cur, x)
    end
    return fields, recursive, reflexive, cur
end

function nestedfieldlevel(e, ty, sort)
    lev = valuesort(e, ty)
    ok = ueq(e.universes, universe!(e.universes, LMax, lev, sort), sort)
    if !ok
        reject("nested constructor field universe too large")
    end
    return true
end

function entercontainerparams(e, cur, params)
    for p in params
        cur = enter(e, cur, p)
    end
    return cur
end

# Generate one motive and its minor premises for every distinct
# container specialization reached from the outer constructors. The container
# telescope comes from an already checked inductive in the environment.
function inductivegroup!(e::ExportEnv, d)
    types = d["types"]
    ids = Int32[name(e, t["name"]) for t in types]
    if !(!isempty(ids) && allunique(ids))
        reject("invalid mutual inductive names")
    end
    t = first(types)
    np, naux, fresh = nat(t["numParams"]), nat(t["numNested"]), Ref(0)
    id, decl, s = inddecl(e, t)
    sortof(e, decl.ty, s)
    outer, _ = telescope(e, evaluate(e, decl.ty, s), np, fresh)
    one = universe!(e.universes, LSucc, ZERO)
    ctx = (; types, ids, np, naux, fresh, id, decl, outer, one)
    group = nestedfamilies!(e, types, s, ctx)
    ctormetadata = nestedconstructors(e, d, ctx, group.ctorlists)
    minors = nestedminors!(e, ctx, group, ctormetadata)
    nestedrecursors!(e, d, ctx, group, minors)
    return installnestedfamilies!(e, ctx, group, minors)
end

function nestedfamilies!(e, types, s, c)
    sorts, indices, outerdecls = Int32[], Vector{Value}[], Declaration[]
    families, ctorlists = Value[], Vector{Int32}[]
    for (j, t) in enumerate(types)
        fid, fd, vars, level = nestedfamily(e, t, j, s, c)
        push!(indices, vars)
        push!(sorts, level)
        push!(families, applied(e, mkconst(e, fid, paramlevels(e, declparams(e, fd))), c.outer))
        push!(outerdecls, fd)
        push!(ctorlists, names(e, t["ctors"]))
    end
    u = groupuniverse(e, sorts, c)
    for (fid, fd) in zip(c.ids, outerdecls)
        e.declarations[fid] = fd
    end
    return (; sorts, indices, families, ctorlists, proprec = u.prop, zero = u.zero)
end

# The kernel gives all types of a group one result universe. The recursor
# eliminates only into `Prop` unless that universe is never zero, since a group
# of several types (any nested group included) has no large elimination otherwise.
function groupuniverse(e, sorts, c)
    level = first(sorts)
    if !(all(l -> ueq(e.universes, l, level), sorts))
        reject("mutually defined inductive types must live in the same universe")
    end
    nonzero = ueq(e.universes, universe!(e.universes, LMax, c.one, level), level)
    return (; prop = !nonzero, zero = ueq(e.universes, level, ZERO))
end

function nestedfamily(e, t, j, s, c)
    if !(names(e, t["all"]) == c.ids && t["numParams"] == c.np && t["numNested"] == c.naux)
        reject("inconsistent mutual inductive group")
    end
    fid, fd, fs = j == 1 ? (c.id, c.decl, s) : inddecl(e, t)
    if !(fd.paramsid == c.decl.paramsid)
        reject("inconsistent mutual universes")
    end
    if !(j == 1)
        sortof(e, fd.ty, fs)
    end
    vars, result = telescope(e, openparams(e, evaluate(e, fd.ty, fs), c.outer), nat(t["numIndices"]), c.fresh)
    result = whnf(e, result)
    if !(issort(e, result))
        reject("expected a sort for mutual or nested inductive")
    end
    return fid, fd, vars, sortlevel(e, result)
end

function nestedconstructors(e, d, c, ctorlists)
    metadata = Dict{Int32, Tuple{Declaration, Int}}()
    offset = 0
    for (fid, ctors) in zip(c.ids, ctorlists), (i, cid) in enumerate(ctors)
        offset += 1
        if !(offset <= length(d["ctors"]))
            reject("missing mutual or nested constructor")
        end
        nestedconstructor!(e, d["ctors"][offset], c, fid, cid, i, metadata)
    end
    if !(offset == length(d["ctors"]))
        reject("extra mutual or nested constructor")
    end
    return metadata
end

function nestedconstructor!(e, ctor, c, fid, cid, i, metadata)
    actual, cd, cs = inddecl(e, ctor)
    if !(cd.paramsid == c.decl.paramsid &&
         name(e, ctor["induct"]) == fid &&
         ctor["numParams"] == c.np &&
         ctor["cidx"] == i - 1 &&
         actual == cid &&
         !haskey(metadata, cid))
        reject("incorrect mutual or nested constructor metadata")
    end
    sortof(e, cd.ty, cs)
    return metadata[cid] = (cd, nat(ctor["numFields"]))
end

function nestedminors!(e, c, g, metadata)
    minors = Vector{RecursorMinor}[]
    outerfamilies = copy(g.families)
    index = 1
    while index <= length(g.families)
        push!(minors, nestedminorgroup!(e, c, g, metadata, outerfamilies, index))
        index += 1
    end
    nm = length(g.families)
    nouter = length(c.ids)
    if !(nm == nouter + c.naux && nm > 1)
        reject("incorrect nested auxiliary count")
    end
    checkgroupflags(c, minors)
    for (cid, (cd, _)) in metadata
        e.declarations[cid] = cd
    end
    return minors
end

function nestedminorgroup!(e, c, g, metadata, outerfamilies, index)
    head, params = spine(e, g.families[index])
    group = RecursorMinor[]
    for cid in g.ctorlists[index]
        push!(group, nestedminor!(e, c, g, metadata, outerfamilies, index, head, params, cid))
    end
    return group
end

function nestedminor!(e, c, g, metadata, outerfamilies, index, head, params, cid)
    nouter = length(c.ids)
    cd = index <= nouter ? metadata[cid][1] : e.declarations[cid]
    cur = evaluate(e, cd.ty, scope(e, cd.paramsid, constlevels(e, head)))
    cur = index <= nouter ? openparams(e, cur, c.outer) : entercontainerparams(e, cur, params)
    ctor = applied(e, mkconst(e, cid, constlevels(e, head)), params)
    fields, recursive, reflexive, cur = nestedfields!(e, cur, index, g, c, outerfamilies)
    constructorIndices = mutualindices(e, cur, g.families[index], g.indices[index], c.ids)
    if !(index > nouter || metadata[cid][2] == length(fields))
        reject("incorrect nested field count")
    end
    return RecursorMinor(ctor, cid, length(params), fields, constructorIndices, recursive, reflexive)
end

# The kernel computes `isRec` and `isReflexive` once for the whole group, over
# the constructors of the nested auxiliary types as well.
function checkgroupflags(c, minors)
    specs = Iterators.flatten(minors)
    isrec = any(spec -> !isempty(spec.recursive), specs)
    reflexive = any(spec -> spec.reflexive, specs)
    for t in c.types
        if !(t["isRec"] == isrec)
            reject("incorrect recursive flag")
        end
        if !(t["isReflexive"] == reflexive)
            reject("incorrect reflexive flag")
        end
    end
end

function nestedrecursors!(e, d, c, g, minors)
    recnames = nestedrecnames(e, d, c, g)
    recs = Dict(name(e, r["name"]) => r for r in d["recs"])
    if !(all(haskey(recs, r) for r in recnames))
        reject("nested recursor names mismatch")
    end
    total = sum(length, minors)
    for (i, rid) in enumerate(recnames)
        checknestedrecursor!(e, recs[rid], rid, i, c, g, minors, total)
    end
    for (i, rid) in enumerate(recnames)
        nestedrules!(e, recs[rid], rid, i, c, g, minors, total, recnames)
    end
end

function nestedrecnames(e, d, c, g)
    nm = length(g.families)
    recnames = Int32[get(e.parts, (fid, "rec"), 0) for fid in c.ids]
    append!(recnames, Int32[get(e.parts, (c.id, "rec_$i"), 0) for i in 1:(c.naux)])
    if any(r -> haskey(e.declarations, r), recnames)
        reject("nested recursor name already declared")
    end
    if !(all(!iszero, recnames) && length(d["recs"]) == nm)
        decline("incomplete nested recursor group")
    end
    return recnames
end

function checknestedrecursor!(e, r, rid, i, c, g, minors, total)
    nm = length(g.families)
    _, rd, rs = inddecl(e, r)
    checknestedmetadata(e, r, rd, i, c, g, total)
    sortof(e, rd.ty, rs)
    cursor = openparams(e, evaluate(e, rd.ty, rs), c.outer)
    motives, cursor = telescope(e, cursor, nm, c.fresh)
    nestedmotives(e, motives, g, rd, c.fresh)
    ms, cursor = telescope(e, cursor, total, c.fresh)
    nestedpremises(e, ms, motives, minors, c.fresh)
    nestedresult(e, cursor, motives[i], g.families[i], g.indices[i], c.fresh)
    return e.declarations[rid] = rd
end

function checknestedmetadata(e, r, rd, i, c, g, total)
    params, recparams = declparams(e, c.decl), declparams(e, rd)
    validlevels = if g.proprec
        rd.paramsid == c.decl.paramsid
    else
        (length(recparams) == length(params) + 1 && @view(recparams[2:end]) == params)
    end
    ok =
        validlevels &&
        names(e, r["all"]) == c.ids &&
        r["numParams"] == c.np &&
        r["numIndices"] == length(g.indices[i]) &&
        r["numMotives"] == length(g.families) &&
        r["numMinors"] == total &&
        r["k"] == false
    if !ok
        reject("incorrect nested recursor metadata")
    end
    return true
end

function nestedresult(e, cursor, motive, family, indices, fresh)
    major = fresh!(e, fresh, applied(e, family, indices))
    motiveAt = applied(e, motive, indices)
    ok = rigid(e, peel(e, openparams(e, cursor, indices), major), applyval(e, motiveAt, major))
    if !ok
        reject("nested recursor result")
    end
    return true
end

function nestedmotives(e, motives, g, rd, fresh)
    targetsort = mksort(e, g.proprec ? ZERO : first(paramlevels(e, declparams(e, rd))))
    for (m, ty, vars) in zip(motives, g.families, g.indices)
        x = fresh!(e, fresh, applied(e, ty, vars))
        if !(rigid(e, peel(e, openparams(e, vartype(e, m), vars), x), targetsort))
            reject("nested motive sort")
        end
    end
end

function nestedpremises(e, ms, motives, minors, fresh)
    mi = 0
    for (j, group) in enumerate(minors), spec in group
        mi += 1
        m = openparams(e, vartype(e, ms[mi]), spec.fields)
        for r in spec.recursive
            m = nestedhypothesis(e, m, motives[r.target], r, fresh)
        end
        resultMotive = applied(e, motives[j], spec.indices)
        if !(rigid(e, m, applyval(e, resultMotive, applied(e, spec.ctor, spec.fields))))
            reject("incorrect nested minor premise")
        end
    end
end

# Peel the induction hypothesis of a recursive field off a minor premise.
function nestedhypothesis(e, m, motive, r, fresh)
    if !(isbinder(e, m) && rec(e, m).pi)
        reject("missing induction hypothesis")
    end
    ih = fresh!(e, fresh, binderdom(e, m))
    target = openparams(e, binderdom(e, m), r.binders)
    if !(rigid(e, target, applyval(e, applied(e, motive, r.indices), applied(e, r.field, r.binders))))
        reject("incorrect induction hypothesis")
    end
    return enter(e, m, ih)
end

function nestedrules!(e, r, rid, i, c, g, minors, total, recnames)
    rd = e.declarations[rid]
    enterparams!(e, declparams(e, rd))
    levels = paramlevels(e, e.params)
    rs = scope(e, e.paramsid, levelsid(e, levels))
    nm = length(g.families)
    rest, _ = telescope(e, openparams(e, evaluate(e, rd.ty, rs), c.outer), nm + total, c.fresh)
    prefix = Value[c.outer; rest]
    recvals = [applied(e, mkconst(e, n, levels), prefix) for n in recnames]
    rules = Dict{Int32, ComputationRule}()
    offset = c.np + nm + sum(length, @view(minors[1:(i - 1)]); init = 0)
    for rule in r["rules"]
        nestedrule!(e, rule, rs, g.ctorlists[i], minors[i], prefix, recvals, offset, rules)
    end
    if !(length(rules) == length(g.ctorlists[i]))
        reject("missing nested computation rule")
    end
    return e.recursors[rid] = RecInfo(c.np, nm, length(g.indices[i]), total, false, rules)
end

function nestedrule!(e, rule, rs, ctors, minors, prefix, recvals, offset, rules)
    cid = name(e, rule["ctor"])
    j = nestedruleindex(cid, ctors, rules)
    spec = minors[j]
    if !(length(spec.fields) == rule["nfields"])
        reject("incorrect nested rule field count")
    end
    rhs = term(e, rule["rhs"])
    infer(e, rhs, rs)
    body = evaluate(e, rhs, rs)
    for x in Iterators.flatten((prefix, spec.fields))
        body = peel(e, body, x; pi = false)
    end
    nestedrulebody(e, spec, prefix[offset + j], recvals, body)
    direct = isempty(spec.recursive) ? Int[] : nothing
    return rules[cid] = ComputationRule(length(spec.fields), rhs, spec.ctorparams, offset + j, direct)
end

function nestedruleindex(cid, ctors, rules)
    j = findfirst(==(cid), ctors)
    if isnothing(j)
        reject("invalid nested rule constructor")
    end
    if !(!haskey(rules, cid))
        reject("invalid nested rule constructor")
    end
    return j
end

# The right-hand side applies the minor premise to the fields and to one
# recursive call for each recursive field, abstracted over its binders.
function nestedrulebody(e, spec, minor, recvals, body)
    h, argv = spine(e, body)
    nf = length(spec.fields)
    if !(rigid(e, h, minor) &&
         length(argv) == nf + length(spec.recursive) &&
         all(rigid(e, a, b) for (a, b) in zip(argv, spec.fields)))
        reject("incorrect nested computation rule")
    end
    for (r, hyp) in zip(spec.recursive, @view argv[(nf + 1):end])
        for y in r.binders
            hyp = peel(e, hyp, y; pi = false)
        end
        call = applyval(e, applied(e, recvals[r.target], r.indices), applied(e, r.field, r.binders))
        if !(rigid(e, hyp, call))
            reject("incorrect nested recursive call in computation rule")
        end
    end
end

function installnestedfamilies!(e, c, g, minors)
    for (i, fid) in enumerate(c.ids)
        ctors = g.ctorlists[i]
        ni = length(g.indices[i])
        e.families[fid] = (Int(c.np), ni, ctors)
        for (cid, spec) in zip(ctors, minors[i])
            e.constructors[cid] = (fid, Int32(c.np), Int32(length(spec.fields)))
        end
        if length(ctors) == 1
            recursive = first(c.types)["isRec"] == true
            e.structures[fid] = StructInfo(only(ctors), c.np, length(only(minors[i]).fields), ni != 0, recursive, false)
        end
    end
end

function mutualindices(e::ExportEnv, result, family, vars, ids)
    head, params = spine(e, family)
    args = familyindices(e, result, head, params, length(vars))
    if any(arg -> any(id -> mentions(e, arg, id), ids), args)
        reject("mutual inductive occurrence in index")
    end
    return args
end

# Container specializations may depend on family parameters and lambda-bound
# variables. Constructor fields cannot escape into an auxiliary motive.
function containerparameter(e::ExportEnv, v, allowed, families, ids)
    v = force(e, v)
    head = headval(e, v)
    if isconst(e, head)
        i = findfirst(==(constname(e, head)), ids)
        if !(isnothing(i))
            return uniformoccurrence(e, v, families[i])
        end
    end
    if isvar(e, v)
        return any(x -> v == x, allowed)
    end
    if islambda(e, v)
        return containerlambda(e, v, allowed, families, ids)
    elseif isapp(e, v)
        return containerapp(e, v, allowed, families, ids)
    end
    return issort(e, v) || isconst(e, v)
end

function containerlambda(e::ExportEnv, v, allowed, families, ids)
    dom = force(e, binderdom(e, v))
    if any(id -> mentions(e, dom, id), ids)
        return false
    end
    if !(containerparameter(e, dom, allowed, families, ids))
        return false
    end
    x = mkvar(e, length(allowed), dom)
    return containerparameter(e, enter(e, v, x), Value[allowed; x], families, ids)
end

function containerapp(e::ExportEnv, v, allowed, families, ids)
    if !(containerparameter(e, apphead(e, v), allowed, families, ids))
        return false
    end
    return all(a -> containerparameter(e, a, allowed, families, ids), arguments(e, v))
end

# An occurrence of a datatype being declared inside a container argument must
# be the declared family applied to its own parameters, as for direct
# occurrences (the kernel's uniform-occurrence check).
function uniformoccurrence(e::ExportEnv, v::Value, family::Value)::Bool
    if rigid(e, v, family)
        return true
    end
    _, params = spine(e, family)
    _, args = spine(e, v)
    if length(args) < length(params)
        return false
    end
    if !(all(rigid(e, a, b) for (a, b) in zip(params, args)))
        reject("nonuniform parameter")
    end
    return false
end
