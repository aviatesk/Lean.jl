struct RecursorMinor
    ctor::Value
    ctorid::Int32
    ctorparams::Int
    fields::Vector{Value}
    indices::Vector{Value}
    recursive::Vector{Tuple{Int,Value,Vector{Value}}}
end

# Find a known family or register a checked container specialization.
function nestedtarget!(e::ExportEnv,ty::Value,ids,families::Vector{Value},indices,ctorlists,outer,
    outerfamilies,naux,nouter)
    hd,as = spine(e,ty)
    target = isconst(e,hd) ? findfirst(==(constname(e,hd)),ids) : nothing
    if !isnothing(target)
        return target,mutualindices(e,ty,families[target],indices[target],ids)
    end
    target = findfirst(v->rigid(e,ty,v),families)
    isnothing(target) || return target,Value[]
    addnestedcontainer!(e,ty,hd,as,ids,families,indices,ctorlists,outer,outerfamilies,naux,nouter),Value[]
end

function addnestedcontainer!(e,ty,hd,as,ids,families,indices,ctorlists,outer,outerfamilies,naux,nouter)
    isconst(e,hd) && haskey(e.families,constname(e,hd)) ||
        decline("nested occurrence outside an inductive parameter")
    containerparams,ni,children = e.families[constname(e,hd)]
    ni == 0 && length(as) == containerparams || decline("indexed nested container")
    all(a->containerparameter(e,a,outer,outerfamilies,ids),as) ||
        decline("open nested container parameter")
    push!(families,ty)
    push!(ctorlists,children)
    push!(indices,Value[])
    target = length(families)
    target <= naux+nouter || reject("too few nested auxiliaries")
    target
end

function nestedfields!(e,cur,index,nouter,proprec,sorts,ids,families,indices,
    ctorlists,outer,outerfamilies,naux,fresh)
    fields = Value[]
    recursive = Tuple{Int,Value,Vector{Value}}[]
    while ispi(e,cur)
        ty = binderdom(e,cur)
        x = fresh!(e,fresh,ty)
        push!(fields,x)
        index <= nouter && !proprec && nestedfieldlevel(e,ty,sorts[index])
        if any(fid->mentions(e,ty,fid),ids)
            target,args = nestedtarget!(e,ty,ids,families,indices,ctorlists,outer,outerfamilies,naux,nouter)
            push!(recursive,(target,x,args))
        end
        cur = enter(e,cur,x)
    end
    fields,recursive,cur
end

function nestedfieldlevel(e,ty,sort)
    lev = valuesort(e,ty)
    ueq(e.universes,universe!(e.universes,LMax,lev,sort),sort) ||
        reject("nested constructor field universe too large")
end

function entercontainerparams(e,cur,params)
    for p in params
        cur = enter(e,cur,p)
    end
    cur
end

# Generate one motive and its minor premises for every distinct
# container specialization reached from the outer constructors. The container
# telescope comes from an already checked inductive in the environment.
function inductivegroup!(e::ExportEnv,d)
    types = d["types"]
    ids = Int32[name(e,t["name"]) for t in types]
    !isempty(ids) && allunique(ids) || reject("invalid mutual inductive names")
    t = first(types)
    np, naux, fresh = nat(t["numParams"]), nat(t["numNested"]), Ref(0)
    id,decl,s = inddecl(e,t)
    sortof(e,decl.ty,s)
    outer,_ = telescope(e,evaluate(e,decl.ty,s),np,fresh)
    one = universe!(e.universes,LSucc,ZERO)
    ctx = (; ids, np, naux, fresh, id, decl, outer, one)
    group = nestedfamilies!(e,types,s,ctx)
    ctormetadata = nestedconstructors(e,d,ctx,group.ctorlists)
    minors = nestedminors!(e,ctx,group,ctormetadata)
    nestedrecursors!(e,d,ctx,group,minors)
    installnestedfamilies!(e,ctx,group,minors)
end

function nestedfamilies!(e,types,s,c)
    sorts, indices, outerdecls = Int32[], Vector{Value}[], Declaration[]
    families, ctorlists = Value[], Vector{Int32}[]
    for (j,t) in enumerate(types)
        fid,fd,vars,level = nestedfamily(e,t,j,s,c)
        push!(indices,vars)
        push!(sorts,level)
        push!(families,applied(e,mkconst(e,fid,paramlevels(e,declparams(e,fd))),c.outer))
        push!(outerdecls,fd)
        push!(ctorlists,names(e,t["ctors"]))
    end
    proprec = all(level->ueq(e.universes,level,ZERO),sorts)
    nonzero = all(level->ueq(e.universes,universe!(e.universes,LMax,c.one,level),level),sorts)
    (proprec && c.naux == 0) || nonzero || decline("mixed mutual universes or nested inductive in Prop")
    c.naux == 0 || all(isempty,indices) || decline("indexed nested inductive")
    for (fid,fd) in zip(c.ids,outerdecls)
        e.declarations[fid] = fd
    end
    (; sorts, indices, families, ctorlists, proprec)
end

function nestedfamily(e,t,j,s,c)
    names(e,t["all"]) == c.ids && t["numParams"] == c.np && t["numNested"] == c.naux ||
        reject("inconsistent mutual inductive group")
    t["isRec"] == true && t["isReflexive"] == false ||
        decline("nonrecursive or reflexive mutual or nested inductive")
    fid,fd,fs = j == 1 ? (c.id,c.decl,s) : inddecl(e,t)
    fd.paramsid == c.decl.paramsid || reject("inconsistent mutual universes")
    j == 1 || sortof(e,fd.ty,fs)
    vars,result = telescope(e,openparams(e,evaluate(e,fd.ty,fs),c.outer),nat(t["numIndices"]),c.fresh)
    result = whnf(e,result)
    issort(e,result) || reject("expected a sort for mutual or nested inductive")
    fid,fd,vars,sortlevel(e,result)
end

function nestedconstructors(e,d,c,ctorlists)
    metadata = Dict{Int32,Tuple{Declaration,Int}}()
    offset = 0
    for (fid,ctors) in zip(c.ids,ctorlists), (i,cid) in enumerate(ctors)
        offset += 1
        offset <= length(d["ctors"]) || reject("missing mutual or nested constructor")
        nestedconstructor!(e,d["ctors"][offset],c,fid,cid,i,metadata)
    end
    offset == length(d["ctors"]) || reject("extra mutual or nested constructor")
    metadata
end

function nestedconstructor!(e,ctor,c,fid,cid,i,metadata)
    actual,cd,cs = inddecl(e,ctor)
    cd.paramsid == c.decl.paramsid && name(e,ctor["induct"]) == fid && ctor["numParams"] == c.np &&
        ctor["cidx"] == i-1 && actual == cid && !haskey(metadata,cid) ||
        reject("incorrect mutual or nested constructor metadata")
    sortof(e,cd.ty,cs)
    metadata[cid] = (cd,nat(ctor["numFields"]))
end

function nestedminors!(e,c,g,metadata)
    minors = Vector{RecursorMinor}[]
    outerfamilies = copy(g.families)
    index = 1
    while index <= length(g.families)
        push!(minors,nestedminorgroup!(e,c,g,metadata,outerfamilies,index))
        index += 1
    end
    nm = length(g.families)
    nouter = length(c.ids)
    nm == nouter+c.naux && nm > 1 || reject("incorrect nested auxiliary count")
    any(spec->!isempty(spec.recursive),Iterators.flatten(@view minors[1:nouter])) ||
        reject("incorrect recursive flag")
    for (cid,(cd,_)) in metadata
        e.declarations[cid] = cd
    end
    minors
end

function nestedminorgroup!(e,c,g,metadata,outerfamilies,index)
    head,params = spine(e,g.families[index])
    group = RecursorMinor[]
    for cid in g.ctorlists[index]
        push!(group,nestedminor!(e,c,g,metadata,outerfamilies,index,head,params,cid))
    end
    group
end

function nestedminor!(e,c,g,metadata,outerfamilies,index,head,params,cid)
    nouter = length(c.ids)
    cd = index <= nouter ? metadata[cid][1] : e.declarations[cid]
    cur = evaluate(e,cd.ty,scope(e,cd.paramsid,constlevels(e,head)))
    cur = index <= nouter ? openparams(e,cur,c.outer) : entercontainerparams(e,cur,params)
    ctor = applied(e,mkconst(e,cid,constlevels(e,head)),params)
    fields,recursive,cur = nestedfields!(e,cur,index,nouter,g.proprec,g.sorts,c.ids,
        g.families,g.indices,g.ctorlists,c.outer,outerfamilies,c.naux,c.fresh)
    constructorIndices = mutualindices(e,cur,g.families[index],g.indices[index],c.ids)
    index > nouter || metadata[cid][2] == length(fields) || reject("incorrect nested field count")
    RecursorMinor(ctor,cid,length(params),fields,constructorIndices,recursive)
end

function nestedrecursors!(e,d,c,g,minors)
    nm = length(g.families)
    recnames = Int32[get(e.parts,(fid,"rec"),0) for fid in c.ids]
    append!(recnames,Int32[get(e.parts,(c.id,"rec_$i"),0) for i in 1:c.naux])
    any(r->haskey(e.declarations,r),recnames) && reject("nested recursor name already declared")
    all(!iszero,recnames) && length(d["recs"]) == nm || decline("incomplete nested recursor group")
    recs = Dict(name(e,r["name"])=>r for r in d["recs"])
    all(haskey(recs,r) for r in recnames) || reject("nested recursor names mismatch")
    total = sum(length,minors)
    for (i,rid) in enumerate(recnames)
        checknestedrecursor!(e,recs[rid],rid,i,c,g,minors,total)
    end
    for (i,rid) in enumerate(recnames)
        nestedrules!(e,recs[rid],rid,i,c,g,minors,total,recnames)
    end
end

function checknestedrecursor!(e,r,rid,i,c,g,minors,total)
    nm = length(g.families)
    _,rd,rs = inddecl(e,r)
    params, recparams = declparams(e,c.decl), declparams(e,rd)
    validlevels = g.proprec ? rd.paramsid == c.decl.paramsid :
        length(recparams) == length(params)+1 && @view(recparams[2:end]) == params
    validlevels && names(e,r["all"]) == c.ids && r["numParams"] == c.np &&
        r["numIndices"] == length(g.indices[i]) &&
        r["numMotives"] == nm && r["numMinors"] == total && r["k"] == false ||
        reject("incorrect nested recursor metadata")
    sortof(e,rd.ty,rs)
    cursor = openparams(e,evaluate(e,rd.ty,rs),c.outer)
    motives,cursor = telescope(e,cursor,nm,c.fresh)
    nestedmotives(e,motives,g,rd,c.fresh)
    ms,cursor = telescope(e,cursor,total,c.fresh)
    nestedpremises(e,ms,motives,minors,c.fresh)
    nestedresult(e,cursor,motives[i],g.families[i],g.indices[i],c.fresh)
    e.declarations[rid] = rd
end

function nestedresult(e,cursor,motive,family,indices,fresh)
    major = fresh!(e,fresh,applied(e,family,indices))
    motiveAt = applied(e,motive,indices)
    rigid(e,peel(e,openparams(e,cursor,indices),major),applyval(e,motiveAt,major)) ||
        reject("nested recursor result")
end

function nestedmotives(e,motives,g,rd,fresh)
    targetsort = mksort(e,g.proprec ? ZERO : first(paramlevels(e,declparams(e,rd))))
    for (m,ty,vars) in zip(motives,g.families,g.indices)
        x = fresh!(e,fresh,applied(e,ty,vars))
        rigid(e,peel(e,openparams(e,vartype(e,m),vars),x),targetsort) || reject("nested motive sort")
    end
end

function nestedpremises(e,ms,motives,minors,fresh)
    mi = 0
    for (j,group) in enumerate(minors), spec in group
        mi += 1
        m = openparams(e,vartype(e,ms[mi]),spec.fields)
        for (target,x,args) in spec.recursive
            m = peel(e,m,fresh!(e,fresh,applyval(e,applied(e,motives[target],args),x)))
        end
        resultMotive = applied(e,motives[j],spec.indices)
        rigid(e,m,applyval(e,resultMotive,applied(e,spec.ctor,spec.fields))) ||
            reject("incorrect nested minor premise")
    end
end

function nestedrules!(e,r,rid,i,c,g,minors,total,recnames)
    rd = e.declarations[rid]
    enterparams!(e,declparams(e,rd))
    levels = paramlevels(e,e.params)
    rs = scope(e,e.paramsid,levelsid(e,levels))
    nm = length(g.families)
    rest,_ = telescope(e,openparams(e,evaluate(e,rd.ty,rs),c.outer),nm+total,c.fresh)
    prefix = Value[c.outer;rest]
    recvals = [applied(e,mkconst(e,n,levels),prefix) for n in recnames]
    rules = Dict{Int32,ComputationRule}()
    offset = c.np + nm + sum(length,@view(minors[1:i-1]);init=0)
    for rule in r["rules"]
        nestedrule!(e,rule,rs,g.ctorlists[i],minors[i],prefix,recvals,offset,rules)
    end
    length(rules) == length(g.ctorlists[i]) || reject("missing nested computation rule")
    e.recursors[rid] = RecInfo(c.np,nm,length(g.indices[i]),total,false,rules)
end

function nestedrule!(e,rule,rs,ctors,minors,prefix,recvals,offset,rules)
    cid = name(e,rule["ctor"])
    j = findfirst(==(cid),ctors)
    isnothing(j) && reject("invalid nested rule constructor")
    !haskey(rules,cid) || reject("invalid nested rule constructor")
    spec = minors[j]
    length(spec.fields) == rule["nfields"] || reject("incorrect nested rule field count")
    rhs = term(e,rule["rhs"])
    infer(e,rhs,rs)
    body = evaluate(e,rhs,rs)
    for x in Iterators.flatten((prefix,spec.fields))
        body = peel(e,body,x;pi=false)
    end
    expected = nestedruleexpected(e,spec,prefix[offset+j],recvals)
    rigid(e,body,expected) || reject("incorrect nested computation rule")
    direct = isempty(spec.recursive) ? Int[] : nothing
    rules[cid] = ComputationRule(length(spec.fields),rhs,spec.ctorparams,offset+j,direct)
end

function nestedruleexpected(e,spec,minor,recvals)
    expected = applied(e,minor,spec.fields)
    for (target,x,args) in spec.recursive
        expected = applyval(e,expected,applyval(e,applied(e,recvals[target],args),x))
    end
    expected
end

function installnestedfamilies!(e,c,g,minors)
    for (i,fid) in enumerate(c.ids)
        ctors = g.ctorlists[i]
        ni = length(g.indices[i])
        e.families[fid] = (Int(c.np),ni,ctors)
        for (cid,spec) in zip(ctors,minors[i])
            e.constructors[cid] = (fid,Int32(c.np),Int32(length(spec.fields)))
        end
        if length(ctors) == 1
            e.structures[fid] = StructInfo(only(ctors),c.np,length(only(minors[i]).fields),ni != 0,true)
        end
    end
end

function mutualindices(e::ExportEnv,result,family,vars,ids)
    head,params = spine(e,family)
    args = familyindices(e,result,head,params,length(vars))
    any(arg->any(id->mentions(e,arg,id),ids),args) &&
        reject("mutual inductive occurrence in index")
    args
end

# Container specializations may depend on family parameters and lambda-bound
# variables. Constructor fields cannot escape into an auxiliary motive.
function containerparameter(e::ExportEnv,v,allowed,families,ids)
    v = force(e,v)
    head = headval(e,v)
    if isconst(e,head)
        i = findfirst(==(constname(e,head)),ids)
        isnothing(i) || return rigid(e,v,families[i])
    end
    isvar(e,v) && return any(x->v == x,allowed)
    if islambda(e,v)
        dom = force(e,binderdom(e,v))
        any(id->mentions(e,dom,id),ids) && return false
        containerparameter(e,dom,allowed,families,ids) || return false
        x = mkvar(e,length(allowed),dom)
        return containerparameter(e,enter(e,v,x),Value[allowed;x],families,ids)
    elseif isapp(e,v)
        containerparameter(e,apphead(e,v),allowed,families,ids) || return false
        return all(a->containerparameter(e,a,allowed,families,ids),arguments(e,v))
    end
    issort(e,v) || isconst(e,v)
end
