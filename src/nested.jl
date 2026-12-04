struct NestedMinor
    ctor::Value
    ctorid::Int32
    ctorparams::Int
    fields::Vector{VVar}
    recursive::Vector{Tuple{Int,VVar}}
end

# Generate one motive and its minor premises for every distinct
# container specialization reached from the outer constructors. The container
# telescope comes from an already checked inductive in the environment.
function nested!(e,d)
    t = only(d["types"])
    np = nat(t["numParams"])
    t["numIndices"] == 0 || decline("indexed nested inductive")
    id,decl,s = inddecl(e,t)
    names(e,t["all"]) == [id] || reject("incorrect nested group")
    sortof(e,decl.ty,s)
    fresh = Ref(0)
    outer,terminal = telescope(e,evaluate(e,decl.ty,s),np,fresh)
    result = whnf(e,terminal)
    result isa VSort || reject("expected a sort for nested inductive")
    one = universe!(e.universes,LSucc,ZERO)
    ueq(e.universes,universe!(e.universes,LMax,one,result.level),result.level) ||
        decline("nested inductive in Prop")
    family = applied(e,VConst(id,s.sub.levels),outer)
    e.declarations[id] = decl
    ctors = names(e,t["ctors"])
    declarations = Dict{Int32,Declaration}()
    for (i,c) in enumerate(d["ctors"])
        cid,cd,cs = inddecl(e,c)
        cd.params == decl.params && name(e,c["induct"]) == id && c["numParams"] == np &&
            c["cidx"] == i-1 && i <= length(ctors) && ctors[i] == cid &&
            !haskey(declarations,cid) || reject("incorrect nested constructor metadata")
        sortof(e,cd.ty,cs)
        declarations[cid] = cd
    end
    length(declarations) == length(ctors) || reject("missing nested constructor")
    families = Value[family]
    ctorlists = [ctors]
    minors = Vector{NestedMinor}[]
    index = 1
    while index <= length(families)
        head,params = spine(families[index])
        group = NestedMinor[]
        for (cidx,cid) in enumerate(ctorlists[index])
            cd = index == 1 ? declarations[cid] : e.declarations[cid]
            cur = evaluate(e,cd.ty,Scope(nothing,cd.params,head.levels))
            if index == 1
                cur = openparams(e,cur,outer)
            else
                for p in params
                    cur = enter(e,cur,p)
                end
            end
            ctor = applied(e,VConst(cid,head.levels),params)
            fields = VVar[]
            recursive = Tuple{Int,VVar}[]
            while cur isa VBinder && cur.pi
                ty = cur.dom
                x = fresh!(fresh,ty)
                push!(fields,x)
                if index == 1
                    lev = valuesort(e,ty)
                    ueq(e.universes,universe!(e.universes,LMax,lev,result.level),result.level) ||
                        reject("nested constructor field universe too large")
                end
                if mentions(e,ty,id)
                    target = findfirst(v->rigid(e,ty,v),families)
                    if isnothing(target)
                        hd,as = spine(ty)
                        hd isa VConst && haskey(e.families,hd.name) ||
                            decline("nested occurrence outside an inductive parameter")
                        containerparams,ni,children = e.families[hd.name]
                        ni == 0 && length(as) == containerparams || decline("indexed nested container")
                        all(a->containerparameter(e,a,outer,family),as) || decline("open nested container parameter")
                        push!(families,ty)
                        push!(ctorlists,children)
                        target = length(families)
                        target <= t["numNested"]+1 || reject("too few nested auxiliaries")
                    end
                    push!(recursive,(target,x))
                end
                cur = enter(e,cur,x)
            end
            rigid(e,cur,families[index]) || reject("nested constructor result mismatch")
            if index == 1
                d["ctors"][cidx]["numFields"] == length(fields) || reject("incorrect nested field count")
            end
            push!(group,NestedMinor(ctor,cid,length(params),fields,recursive))
        end
        push!(minors,group)
        index += 1
    end
    nm = length(families)
    nm == t["numNested"]+1 && nm > 1 && t["isRec"] === true && t["isReflexive"] === false ||
        reject("incorrect nested inductive flags")
    for (id,d) in declarations
        e.declarations[id] = d
    end

    recnames = Int32[get(e.parts,(id,i==1 ? "rec" : "rec_$(i-1)"),0) for i in 1:nm]
    any(r->haskey(e.declarations,r),recnames) && reject("nested recursor name already declared")
    all(!iszero,recnames) && length(d["recs"]) == nm || decline("incomplete nested recursor group")
    recs = Dict(name(e,r["name"])=>r for r in d["recs"])
    all(haskey(recs,r) for r in recnames) || reject("nested recursor names mismatch")
    total = sum(length,minors)
    for (i,rid) in enumerate(recnames)
        r = recs[rid]
        _,rd,rs = inddecl(e,r)
        length(rd.params) == length(decl.params)+1 && rd.params[2:end] == decl.params &&
            names(e,r["all"]) == [id] && r["numParams"] == np && r["numIndices"] == 0 &&
            r["numMotives"] == nm && r["numMinors"] == total && r["k"] === false ||
            reject("incorrect nested recursor metadata")
        sortof(e,rd.ty,rs)
        cursor = openparams(e,evaluate(e,rd.ty,rs),outer)
        motives,cursor = telescope(e,cursor,nm,fresh)
        for (m,ty) in zip(motives,families)
            x = fresh!(fresh,ty)
            rigid(e,peel(e,m.ty,x),VSort(first(rs.sub.levels))) || reject("nested motive sort")
        end
        ms,cursor = telescope(e,cursor,total,fresh)
        mi = 0
        for (j,group) in enumerate(minors), spec in group
            mi += 1
            m = openparams(e,ms[mi].ty,spec.fields)
            for (target,x) in spec.recursive
                m = peel(e,m,fresh!(fresh,applyval(e,motives[target],x)))
            end
            rigid(e,m,applyval(e,motives[j],applied(e,spec.ctor,spec.fields))) ||
                reject("incorrect nested minor premise")
        end
        major = fresh!(fresh,families[i])
        rigid(e,peel(e,cursor,major),applyval(e,motives[i],major)) || reject("nested recursor result")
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
            !isnothing(j) && !haskey(rules,cid) || reject("invalid nested rule constructor")
            spec = minors[i][j]
            length(spec.fields) == rule["nfields"] || reject("incorrect nested rule field count")
            rhs = term(e,rule["rhs"])
            infer(e,rhs,rs)
            body = evaluate(e,rhs,rs)
            for x in Iterators.flatten((prefix,spec.fields))
                body = peel(e,body,x;pi=false)
            end
            expected = applied(e,prefix[offset+j],spec.fields)
            for (target,x) in spec.recursive
                expected = applyval(e,expected,applyval(e,recvals[target],x))
            end
            rigid(e,body,expected) || reject("incorrect nested computation rule")
            direct = isempty(spec.recursive) ? Int[] : nothing
            rules[cid] = ComputationRule(length(spec.fields),rhs,spec.ctorparams,offset+j,direct)
        end
        length(rules) == length(ctorlists[i]) || reject("missing nested computation rule")
        e.recursors[rid] = RecInfo(np,nm,0,total,false,rules)
    end
    e.families[id] = (np,0,ctors)
end

# Container specializations may depend on family parameters and lambda-bound
# variables. Constructor fields cannot escape into an auxiliary motive.
function containerparameter(e,v,allowed,family)
    v = force(v)
    head = headval(v)
    id = headval(family).name
    head isa VConst && head.name == id && return rigid(e,v,family)
    v isa VVar && return any(x->v === x,allowed)
    if v isa VBinder && !v.pi
        mentions(e,v.dom,id) && return false
        containerparameter(e,v.dom,allowed,family) || return false
        x = VVar(length(allowed),v.dom)
        return containerparameter(e,enter(e,v,x),VVar[allowed;x],family)
    elseif v isa VApp
        return containerparameter(e,v.fn,allowed,family) && containerparameter(e,v.arg,allowed,family)
    end
    v isa Union{VSort,VConst}
end
