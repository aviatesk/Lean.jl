struct RecursorMinor
    ctor::Value
    ctorid::Int32
    ctorparams::Int
    fields::Vector{VVar}
    indices::Vector{Value}
    recursive::Vector{Tuple{Int,VVar,Vector{Value}}}
end

# Generate one motive and its minor premises for every distinct
# container specialization reached from the outer constructors. The container
# telescope comes from an already checked inductive in the environment.
function inductivegroup!(e::ExportEnv,d)
    types = d["types"]
    ids = Int32[name(e,t["name"]) for t in types]
    !isempty(ids) && allunique(ids) || reject("invalid mutual inductive names")
    nouter = length(ids)
    t = first(types)
    np = nat(t["numParams"])
    naux = nat(t["numNested"])
    fresh = Ref(0)
    id,decl,s = inddecl(e,t)
    sortof(e,decl.ty,s)
    outer,_ = telescope(e,evaluate(e,decl.ty,s),np,fresh)
    one = universe!(e.universes,LSucc,ZERO)
    sorts = Int32[]
    indices = Vector{VVar}[]
    outerdecls = Declaration[]
    families = Value[]
    ctorlists = Vector{Int32}[]
    for (j,t) in enumerate(types)
        names(e,t["all"]) == ids && t["numParams"] == np && t["numNested"] == naux ||
            reject("inconsistent mutual inductive group")
        t["isRec"] === true && t["isReflexive"] === false ||
            decline("nonrecursive or reflexive mutual or nested inductive")
        fid,fd,fs = j == 1 ? (id,decl,s) : inddecl(e,t)
        fd.params == decl.params || reject("inconsistent mutual universes")
        j == 1 || sortof(e,fd.ty,fs)
        vars,result = telescope(e,openparams(e,evaluate(e,fd.ty,fs),outer),nat(t["numIndices"]),fresh)
        result = whnf(e,result)
        result isa VSort || reject("expected a sort for mutual or nested inductive")
        push!(indices,vars)
        push!(sorts,result.level)
        push!(families,applied(e,VConst(fid,fs.sub.levels),outer))
        push!(outerdecls,fd)
        push!(ctorlists,names(e,t["ctors"]))
    end
    proprec = all(level->ueq(e.universes,level,ZERO),sorts)
    nonzero = all(level->ueq(e.universes,universe!(e.universes,LMax,one,level),level),sorts)
    (proprec && naux == 0) || nonzero || decline("mixed mutual universes or nested inductive in Prop")
    naux == 0 || all(isempty,indices) || decline("indexed nested inductive")
    for (fid,fd) in zip(ids,outerdecls)
        e.declarations[fid] = fd
    end
    ctormetadata = Dict{Int32,Tuple{Declaration,Int}}()
    offset = 0
    for (fid,ctors) in zip(ids,ctorlists)
        for (i,cid) in enumerate(ctors)
            offset += 1
            offset <= length(d["ctors"]) || reject("missing mutual or nested constructor")
            c = d["ctors"][offset]
            actual,cd,cs = inddecl(e,c)
            cd.params == decl.params && name(e,c["induct"]) == fid && c["numParams"] == np &&
                c["cidx"] == i-1 && actual == cid && !haskey(ctormetadata,cid) ||
                reject("incorrect mutual or nested constructor metadata")
            sortof(e,cd.ty,cs)
            ctormetadata[cid] = (cd,nat(c["numFields"]))
        end
    end
    offset == length(d["ctors"]) || reject("extra mutual or nested constructor")
    minors = Vector{RecursorMinor}[]
    outerfamilies = copy(families)
    index = 1
    while index <= length(families)
        head,params = spine(families[index])
        group = RecursorMinor[]
        for cid in ctorlists[index]
            cd = index <= nouter ? ctormetadata[cid][1] : e.declarations[cid]
            cur = evaluate(e,cd.ty,Scope(nothing,cd.params,head.levels))
            if index <= nouter
                cur = openparams(e,cur,outer)
            else
                for p in params
                    cur = enter(e,cur,p)
                end
            end
            ctor = applied(e,VConst(cid,head.levels),params)
            fields = VVar[]
            recursive = Tuple{Int,VVar,Vector{Value}}[]
            while cur isa VBinder && cur.pi
                ty = cur.dom
                x = fresh!(fresh,ty)
                push!(fields,x)
                if index <= nouter && !proprec
                    lev = valuesort(e,ty)
                    ueq(e.universes,universe!(e.universes,LMax,lev,sorts[index]),sorts[index]) ||
                        reject("nested constructor field universe too large")
                end
                if any(fid->mentions(e,ty,fid),ids)
                    hd,as = spine(ty)
                    target = hd isa VConst ? findfirst(==(hd.name),ids) : nothing
                    recursiveIndices = Value[]
                    if !isnothing(target)
                        recursiveIndices = mutualindices(e,ty,families[target],indices[target],ids)
                    else
                        target = findfirst(v->rigid(e,ty,v),families)
                    end
                    if isnothing(target)
                        hd isa VConst && haskey(e.families,hd.name) ||
                            decline("nested occurrence outside an inductive parameter")
                        containerparams,ni,children = e.families[hd.name]
                        ni == 0 && length(as) == containerparams || decline("indexed nested container")
                        all(a->containerparameter(e,a,outer,outerfamilies,ids),as) || decline("open nested container parameter")
                        push!(families,ty)
                        push!(ctorlists,children)
                        push!(indices,VVar[])
                        target = length(families)
                        target <= naux+nouter || reject("too few nested auxiliaries")
                    end
                    push!(recursive,(target,x,recursiveIndices))
                end
                cur = enter(e,cur,x)
            end
            constructorIndices = mutualindices(e,cur,families[index],indices[index],ids)
            if index <= nouter
                ctormetadata[cid][2] == length(fields) || reject("incorrect nested field count")
            end
            push!(group,RecursorMinor(ctor,cid,length(params),fields,constructorIndices,recursive))
        end
        push!(minors,group)
        index += 1
    end
    nm = length(families)
    nm == nouter+naux && nm > 1 || reject("incorrect nested auxiliary count")
    any(spec->!isempty(spec.recursive),Iterators.flatten(@view minors[1:nouter])) ||
        reject("incorrect recursive flag")
    for (cid,(cd,_)) in ctormetadata
        e.declarations[cid] = cd
    end

    recnames = Int32[get(e.parts,(fid,"rec"),0) for fid in ids]
    append!(recnames,Int32[get(e.parts,(id,"rec_$i"),0) for i in 1:naux])
    any(r->haskey(e.declarations,r),recnames) && reject("nested recursor name already declared")
    all(!iszero,recnames) && length(d["recs"]) == nm || decline("incomplete nested recursor group")
    recs = Dict(name(e,r["name"])=>r for r in d["recs"])
    all(haskey(recs,r) for r in recnames) || reject("nested recursor names mismatch")
    total = sum(length,minors)
    for (i,rid) in enumerate(recnames)
        r = recs[rid]
        _,rd,rs = inddecl(e,r)
        validlevels = proprec ? rd.params == decl.params :
            length(rd.params) == length(decl.params)+1 && rd.params[2:end] == decl.params
        validlevels && names(e,r["all"]) == ids && r["numParams"] == np &&
            r["numIndices"] == length(indices[i]) &&
            r["numMotives"] == nm && r["numMinors"] == total && r["k"] === false ||
            reject("incorrect nested recursor metadata")
        sortof(e,rd.ty,rs)
        cursor = openparams(e,evaluate(e,rd.ty,rs),outer)
        motives,cursor = telescope(e,cursor,nm,fresh)
        targetsort = VSort(proprec ? ZERO : first(rs.sub.levels))
        for (m,ty,vars) in zip(motives,families,indices)
            x = fresh!(fresh,applied(e,ty,vars))
            rigid(e,peel(e,openparams(e,m.ty,vars),x),targetsort) || reject("nested motive sort")
        end
        ms,cursor = telescope(e,cursor,total,fresh)
        mi = 0
        for (j,group) in enumerate(minors), spec in group
            mi += 1
            m = openparams(e,ms[mi].ty,spec.fields)
            for (target,x,args) in spec.recursive
                m = peel(e,m,fresh!(fresh,applyval(e,applied(e,motives[target],args),x)))
            end
            resultMotive = applied(e,motives[j],spec.indices)
            rigid(e,m,applyval(e,resultMotive,applied(e,spec.ctor,spec.fields))) ||
                reject("incorrect nested minor premise")
        end
        major = fresh!(fresh,applied(e,families[i],indices[i]))
        motiveAt = applied(e,motives[i],indices[i])
        rigid(e,peel(e,openparams(e,cursor,indices[i]),major),applyval(e,motiveAt,major)) || reject("nested recursor result")
        e.declarations[rid] = rd
    end
    for (i,rid) in enumerate(recnames)
        r = recs[rid]
        rd = e.declarations[rid]
        rs = Scope(nothing,rd.params,Int32[universe!(e.universes,LParam,p) for p in rd.params])
        rest,_ = telescope(e,openparams(e,evaluate(e,rd.ty,rs),outer),nm+total,fresh)
        prefix = VVar[outer;rest]
        recvals = [applied(e,VConst(n,rs.sub.levels),prefix) for n in recnames]
        rules = Dict{Int32,ComputationRule}()
        offset = np + nm + sum(length,@view(minors[1:i-1]);init=0)
        for rule in r["rules"]
            cid = name(e,rule["ctor"])
            j = findfirst(==(cid),ctorlists[i])
            isnothing(j) && reject("invalid nested rule constructor")
            !haskey(rules,cid) || reject("invalid nested rule constructor")
            spec = minors[i][j]
            length(spec.fields) == rule["nfields"] || reject("incorrect nested rule field count")
            rhs = term(e,rule["rhs"])
            infer(e,rhs,rs)
            body = evaluate(e,rhs,rs)
            for x in Iterators.flatten((prefix,spec.fields))
                body = peel(e,body,x;pi=false)
            end
            expected = applied(e,prefix[offset+j],spec.fields)
            for (target,x,args) in spec.recursive
                expected = applyval(e,expected,applyval(e,applied(e,recvals[target],args),x))
            end
            rigid(e,body,expected) || reject("incorrect nested computation rule")
            direct = isempty(spec.recursive) ? Int[] : nothing
            rules[cid] = ComputationRule(length(spec.fields),rhs,spec.ctorparams,offset+j,direct)
        end
        length(rules) == length(ctorlists[i]) || reject("missing nested computation rule")
        e.recursors[rid] = RecInfo(np,nm,length(indices[i]),total,false,rules)
    end
    for (i,fid) in enumerate(ids)
        ctors = ctorlists[i]
        ni = length(indices[i])
        e.families[fid] = (Int(np),ni,ctors)
        if nonzero
            for (cid,spec) in zip(ctors,minors[i])
                e.datactors[cid] = (Int(np),Int(np)+length(spec.fields))
            end
        end
        if length(ctors) == 1
            e.structures[fid] = StructInfo(only(ctors),np,length(only(minors[i]).fields),ni != 0,true)
        end
    end
end

function mutualindices(e::ExportEnv,result,family,vars,ids)
    head,params = spine(family)
    args = familyindices(e,result,head,params,length(vars))
    any(arg->any(id->mentions(e,arg,id),ids),args) &&
        reject("mutual inductive occurrence in index")
    args
end

# Container specializations may depend on family parameters and lambda-bound
# variables. Constructor fields cannot escape into an auxiliary motive.
function containerparameter(e::ExportEnv,v,allowed,families,ids)
    v = force(v)
    head = headval(v)
    if head isa VConst
        i = findfirst(==(head.name),ids)
        isnothing(i) || return rigid(e,v,families[i])
    end
    v isa VVar && return any(x->v === x,allowed)
    if v isa VBinder && !v.pi
        any(id->mentions(e,v.dom,id),ids) && return false
        containerparameter(e,v.dom,allowed,families,ids) || return false
        x = VVar(length(allowed),v.dom)
        return containerparameter(e,enter(e,v,x),VVar[allowed;x],families,ids)
    elseif v isa VApp
        return containerparameter(e,v.fn,allowed,families,ids) && containerparameter(e,v.arg,allowed,families,ids)
    end
    v isa Union{VSort,VConst}
end
