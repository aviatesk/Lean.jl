const NOARGS = Value[]
function spine(@nospecialize(v::Value))
    v = force(v)
    v isa VApp || return v,NOARGS
    args = Vector{Value}(undef,v.arity)
    for i in length(args):-1:1
        cell = v::VApp
        args[i] = cell.arg
        v = cell.fn
    end
    v,args
end

function spinearg(@nospecialize(v::Value),i::Integer)::Value
    v isa VApp || reject("constructor field missing")
    cell = v
    1 <= i <= cell.arity || reject("constructor field missing")
    for _ in 1:cell.arity-i
        cell = cell.fn::VApp
    end
    cell.arg
end
function applied(e::ExportEnv, @nospecialize(head::Value), args)
    for arg in args
        head = applyval(e,head,arg)
    end
    head
end
fresh!(counter,ty) = VVar((counter[] -= 1),ty)

# Generated recursors and computation rules must agree even at proof-valued
# positions. Ordinary type conversion would erase precisely those differences.
function rigid(e::ExportEnv,a::Value,b::Value,k=0)::Bool
    Base.@nospecialize a b
    a,b = force(a),force(b)
    a === b && return true
    a isa VNat && b isa VNat && return a.value == b.value
    a isa VNat && b isa VConst && b.name == e.nat[2] && return iszero(a.value)
    b isa VNat && a isa VConst && a.name == e.nat[2] && return iszero(b.value)
    rigidshape(e,a,b,k) && return true
    a1,b1 = unfold(e,a),unfold(e,b)
    isnothing(a1) && isnothing(b1) && return false
    rigid(e,isnothing(a1) ? a : a1,isnothing(b1) ? b : b1,k)
end
function rigidshape(e::ExportEnv,a::Value,b::Value,k)::Bool
    Base.@nospecialize a b
    if a isa VConst && b isa VConst
        return a.name == b.name && length(a.levels) == length(b.levels) &&
            all(ueq(e.universes,i,j) for (i,j) in zip(a.levels,b.levels))
    elseif a isa VVar && b isa VVar
        return a === b
    elseif a isa VApp && b isa VApp
        return a.arity == b.arity && rigidshape(e,a.head,b.head,k) &&
            rigid(e,a.fn,b.fn,k) && rigid(e,a.arg,b.arg,k)
    elseif a isa VProj && b isa VProj
        return a.name == b.name && a.index == b.index && rigid(e,a.source,b.source,k)
    elseif a isa VSort && b isa VSort
        return ueq(e.universes,a.level,b.level)
    elseif a isa VBinder && b isa VBinder && a.pi == b.pi && rigid(e,a.dom,b.dom,k)
        x = VVar(k,a.dom)
        return rigid(e,enter(e,a,x),enter(e,b,x),k+1)
    end
    false
end
function mentions(e::ExportEnv,@nospecialize(v::Value),id,k=0)::Bool
    v = force(v)
    v isa VConst && return v.name == id
    v isa VApp && return mentions(e,v.fn,id,k) || mentions(e,v.arg,id,k)
    v isa VProj && return mentions(e,v.source,id,k)
    if v isa VBinder
        return mentions(e,v.dom,id,k) || mentions(e,enter(e,v,VVar(k,v.dom)),id,k+1)
    end
    false
end

function fieldbinder(e::ExportEnv,@nospecialize(ty::Value))::VBinder
    ty isa VBinder && ty.pi && return ty
    ty = whnf(e,ty)
    ty isa VBinder || reject("expected constructor telescope")
    ty.pi || reject("expected constructor telescope")
    ty
end

function projectiontype(e::ExportEnv,id::Int32,index::Integer,
                        @nospecialize(source::Value),@nospecialize(ty::Value))::Value
    ty = whnf(e,ty)
    head = headval(ty)
    head isa VConst || reject("projection source type mismatch")
    head.name == id || reject("projection source type mismatch")
    st = get(e.structures,id,nothing)
    isnothing(st) && reject("projection from non-structure")
    index < st.nfields || reject("projection index out of bounds")
    d = e.declarations[st.ctor]
    cur = evaluate(e,d.ty,Scope(nothing,d.params,head.levels))
    if st.nparams == 1
        cur = enter(e,fieldbinder(e,cur),spinearg(ty,1))
    elseif st.nparams > 1
        _,args = spine(ty)
        for arg in @view args[1:st.nparams]
            cur = enter(e,fieldbinder(e,cur),arg)
        end
    end
    prop = ueq(e.universes,valuesort(e,ty),ZERO)
    for i in 0:index
        binder = fieldbinder(e,cur)
        if i == index
            prop && !ueq(e.universes,valuesort(e,binder.dom),ZERO) && reject("data projection from proposition")
            return binder.dom
        end
        body = binder.closure.body
        readsfield = !iszero(e.facts[body].mask & 1)
        if readsfield && prop && !ueq(e.universes,valuesort(e,binder.dom),ZERO)
            # A deep subexpression can saturate the mask before binders
            # shift it back down. Check the exact dependency before rejecting.
            usesbound(e,body,0) && reject("dependent projection past data in proposition")
            readsfield = false
        end
        cur = enter(e,binder,readsfield ? VProj(id,i,source) : source)
    end
    error("unreachable field index")
end

function usesbound(e::ExportEnv,id,idx)::Bool
    todo = Tuple{Int32,Int}[(id,idx)]
    seen = Set{Tuple{Int32,Int}}()
    while !isempty(todo)
        item = pop!(todo)
        id,idx = item
        f = e.facts[id]
        idx >= f.support && continue
        idx == f.support-1 && return true
        idx < 64 && iszero((f.mask >> idx) & 1) && continue
        item in seen && continue
        push!(seen,item)
        n = e.nodes[id]
        if n.tag == App
            push!(todo,(n.a,idx),(n.b,idx))
        elseif n.tag in (Lam,Pi)
            push!(todo,(n.a,idx),(n.b,idx+1))
        elseif n.tag == LetTerm
            push!(todo,(n.a,idx),(n.b,idx),(n.c,idx+1))
        elseif n.tag == Proj || n.tag == Annot
            push!(todo,(n.tag == Proj ? n.c : n.a,idx))
        end
    end
    false
end
function valuesort(e::ExportEnv,v::Value)::Int32
    Base.@nospecialize v
    v = force(v)
    if v isa VSort
        return universe!(e.universes,LSucc,v.level)
    elseif v isa VBinder && v.pi
        # Bound variables introduced here only supply their types.
        return universe!(e.universes,LIMax,valuesort(e,v.dom),
                         valuesort(e,enter(e,v,VVar(0,v.dom))))
    end
    t = neutraltype(e,v)
    isnothing(t) && decline("unsupported constructor field type")
    t = whnf(e,t)
    t isa VSort || reject("expected field type")
    t.level
end
function peel(e::ExportEnv,v,x; pi=true)
    v isa VBinder && v.pi == pi && rigid(e,v.dom,x.ty) ||
        reject("generated telescope domain mismatch")
    enter(e,v,x)
end
function telescope(e::ExportEnv,v,n,counter)
    xs = VVar[]
    for _ in 1:n
        v isa VBinder || (v = whnf(e,v))
        v isa VBinder || reject("inductive telescope is too short")
        v.pi || reject("inductive telescope is too short")
        x = fresh!(counter,v.dom)
        push!(xs,x)
        v = enter(e,v,x)
    end
    xs, v
end
function familyindices(e::ExportEnv,result,family,params,ni)
    head,args = spine(result)
    rigid(e,head,family) && length(args) == length(params)+ni ||
        reject("wrong inductive family or index count")
    all(rigid(e,a,b) for (a,b) in zip(params,args)) || reject("nonuniform parameter")
    indices = args[length(params)+1:end]
    any(x->mentions(e,x,family.name),indices) && reject("inductive occurrence in index")
    indices
end
function openparams(e::ExportEnv, ty, params)
    for x in params
        ty = peel(e,ty,x)
    end
    ty
end
function inddecl(e::ExportEnv,d)
    d["isUnsafe"] === false || decline("unsafe inductive declaration")
    id = name(e,d["name"])
    id != 1 && !haskey(e.declarations,id) || reject("duplicate declaration")
    ps = names(e,d["levelParams"])
    allunique(ps) && !(1 in ps) || reject("invalid universe parameters")
    us = Int32[universe!(e.universes,LParam,p) for p in ps]
    id, Declaration(ps,term(e,d["type"]),0), Scope(nothing,ps,us)
end
function inductive!(e::ExportEnv,d)
    length(d["types"]) == 1 || return inductivegroup!(e,d)
    t = only(d["types"])
    t["numNested"] == 0 || return inductivegroup!(e,d)
    length(d["recs"]) == 1 || reject("expected a single recursor")
    id,decl,s = inddecl(e,t)
    names(e,t["all"]) == [id] || reject("incorrect inductive group")
    sortof(e,decl.ty,s)
    family = VConst(id,s.sub.levels)
    np,ni = nat(t["numParams"]),nat(t["numIndices"])
    fresh = Ref(0)
    params,indexTy = telescope(e,evaluate(e,decl.ty,s),np,fresh)
    indices,terminal = telescope(e,indexTy,ni,fresh)
    terminal isa VSort || (terminal = whnf(e,terminal))
    terminal isa VSort || reject("family does not return a sort")
    e.declarations[id] = decl
    constructors = d["ctors"]
    nctors = length(constructors)
    ctorids = names(e,t["ctors"])
    ctorids == [name(e,c["name"]) for c in constructors] && allunique(ctorids) ||
        reject("constructor list mismatch")
    # Large elimination from a proposition is restricted to empty types or
    # singleton constructors with no computational choice of fields.
    nonzero = ueq(e.universes,universe!(e.universes,LMax,
                       universe!(e.universes,LSucc,ZERO),terminal.level),terminal.level)
    singleton = nctors <= 1
    isrec = false
    reflexive = false
    ctorinfo = []
    for (i,c) in enumerate(constructors)
        cid,cd,cs = inddecl(e,c)
        cd.params == decl.params && name(e,c["induct"]) == id &&
            c["cidx"] == i-1 && c["numParams"] == np || reject("constructor metadata")
        sortof(e,cd.ty,cs)
        fieldTy = openparams(e,evaluate(e,cd.ty,cs),params)
        fields,result = telescope(e,fieldTy,nat(c["numFields"]),fresh)
        out = familyindices(e,result,family,params,ni)
        recursive = Tuple{VVar,Vector{VVar},Vector{Value}}[]
        for x in fields
            lev = valuesort(e,x.ty)
            ueq(e.universes,terminal.level,ZERO) ||
                ueq(e.universes,universe!(e.universes,LMax,lev,terminal.level),terminal.level) ||
                reject("constructor field universe too large")
            if mentions(e,x.ty,id)
                target = whnf(e,x.ty)
                binders = VVar[]
                while target isa VBinder && target.pi
                    mentions(e,target.dom,id) && reject("negative inductive occurrence")
                    y = fresh!(fresh,target.dom)
                    push!(binders,y)
                    target = whnf(e,enter(e,target,y))
                end
                hd = headval(target)
                hd isa VConst || decline("nested recursive field")
                hd.name == id || decline("nested recursive field")
                reflexive |= !isempty(binders)
                push!(recursive,(x,binders,familyindices(e,target,family,params,ni)))
            end
            singleton &= ueq(e.universes,lev,ZERO) || any(y->x === force(y),out)
        end
        isrec |= !isempty(recursive)
        push!(ctorinfo,(cid,cd,fields,out,recursive))
    end
    t["isRec"] == isrec || reject("incorrect recursive flag")
    t["isReflexive"] == reflexive || reject("incorrect reflexive flag")
    for (cid,cd,_,_,_) in ctorinfo
        e.declarations[cid] = cd
    end

    r = only(d["recs"])
    rid,rd,rs = inddecl(e,r)
    get(e.parts,(id,"rec"),0) == rid || reject("incorrect recursor name")
    names(e,r["all"]) == [id] && r["numParams"] == np && r["numIndices"] == ni &&
        r["numMotives"] == 1 && r["numMinors"] == nctors || reject("incorrect recursor metadata")
    isk = ueq(e.universes,terminal.level,ZERO) && nctors == 1 && isempty(ctorinfo[1][3])
    r["k"] == isk || reject("incorrect K flag")
    if nonzero || singleton
        length(rd.params) == length(decl.params)+1 && rd.params[2:end] == decl.params ||
            reject("incorrect large elimination universe")
        target = VSort(first(rs.sub.levels))
    else
        rd.params == decl.params || reject("large elimination from Prop")
        target = VSort(ZERO)
    end
    sortof(e,rd.ty,rs)
    cursor = openparams(e,evaluate(e,rd.ty,rs),params)
    cursor isa VBinder || reject("missing motive")
    cursor.pi || reject("missing motive")
    motive = fresh!(fresh,cursor.dom)
    familyAt = applied(e,applied(e,family,params),indices)
    major = fresh!(fresh,familyAt)
    motiveBody = openparams(e,motive.ty,indices)
    rigid(e,peel(e,motiveBody,major),target) || reject("incorrect motive sort")
    cursor = enter(e,cursor,motive)
    minors = VVar[]
    for (cid,_,fields,out,recursive) in ctorinfo
        cursor isa VBinder || reject("missing minor premise")
        cursor.pi || reject("missing minor premise")
        minor = fresh!(fresh,cursor.dom)
        push!(minors,minor)
        m = openparams(e,minor.ty,fields)
        for (x,binders,args) in recursive
            m isa VBinder || reject("missing induction hypothesis")
            m.pi || reject("missing induction hypothesis")
            ih = fresh!(fresh,m.dom)
            target = openparams(e,m.dom,binders)
            rigid(e,target,applyval(e,applied(e,motive,args),applied(e,x,binders))) ||
                reject("incorrect induction hypothesis")
            m = enter(e,m,ih)
        end
        ctor = applied(e,applied(e,VConst(cid,s.sub.levels),params),fields)
        rigid(e,m,applyval(e,applied(e,motive,out),ctor)) || reject("incorrect minor premise result")
        cursor = enter(e,cursor,minor)
    end
    result = peel(e,openparams(e,cursor,indices),major)
    rigid(e,result,applyval(e,applied(e,motive,indices),major)) || reject("incorrect recursor result")

    e.declarations[rid] = rd
    prefix = VVar[params; motive; minors]
    rec = applied(e,VConst(rid,rs.sub.levels),prefix)
    rules = Dict{Int32,ComputationRule}()
    length(r["rules"]) == nctors || reject("missing computation rules")
    for rule in r["rules"]
        cid = name(e,rule["ctor"])
        i = findfirst(==(cid),ctorids)
        isnothing(i) && reject("invalid computation rule constructor")
        haskey(rules,cid) && reject("invalid computation rule constructor")
        _,_,fields,_,recursive = ctorinfo[i]
        rule["nfields"] == length(fields) || reject("incorrect rule field count")
        rhs = term(e,rule["rhs"])
        # Before evaluation, verify every subterm, including annotations in
        # branches that beta-reduction could discard.
        infer(e,rhs,rs)
        val = evaluate(e,rhs,rs)
        for arg in Iterators.flatten((prefix,fields))
            val = peel(e,val,arg;pi=false)
        end
        h,argv = spine(val)
        rigid(e,h,minors[i]) && length(argv) == length(fields)+length(recursive) &&
            all(rigid(e,a,b) for (a,b) in zip(argv,fields)) || reject("incorrect computation rule")
        for ((x,binders,args),hyp) in zip(recursive, @view argv[length(fields)+1:end])
            for y in binders
                hyp = peel(e,hyp,y;pi=false)
            end
            rigid(e,hyp,applyval(e,applied(e,rec,args),applied(e,x,binders))) ||
                reject("incorrect recursive call in computation rule")
        end
        direct = Int[]
        for (x,binders,recindices) in recursive
            field = findfirst(y->y === x,fields)
            if !isempty(binders) || !isempty(recindices) || isnothing(field)
                direct = nothing
                break
            end
            push!(direct,field)
        end
        rules[cid] = ComputationRule(length(fields),rhs,np,np+1+i,direct)
    end
    e.recursors[rid] = RecInfo(np,1,ni,nctors,isk,rules)
    e.families[id] = (Int(np),Int(ni),ctorids)
    one = universe!(e.universes,LSucc,ZERO)
    if ueq(e.universes,universe!(e.universes,LMax,terminal.level,one),terminal.level)
        for (i,cid) in enumerate(ctorids)
            e.datactors[cid] = (Int(np),Int(np)+length(ctorinfo[i][3]))
        end
    end
    if nctors == 1
        e.structures[id] = StructInfo(only(ctorids),np,length(ctorinfo[1][3]),ni != 0,isrec)
    end
    if id == get(e.parts,(Int32(1),"Nat"),0) && isempty(s.sub.params) && np == ni == 0 &&
       nctors == 2 && !reflexive && isempty(ctorinfo[1][3]) && length(ctorinfo[2][3]) == 1 &&
       length(ctorinfo[2][5]) == 1 && ueq(e.universes,terminal.level,universe!(e.universes,LSucc,ZERO)) &&
       ctorids == [get(e.parts,(id,"zero"),0),get(e.parts,(id,"succ"),0)]
        e.nat = (id,ctorids[1],ctorids[2])
    end
    if id == get(e.parts,(Int32(1),"Bool"),0) && isempty(s.sub.params) && np == ni == 0 &&
       nctors == 2 && all(c->isempty(c[3]),ctorinfo) &&
       ueq(e.universes,terminal.level,universe!(e.universes,LSucc,ZERO)) &&
       ctorids == [get(e.parts,(id,"false"),0),get(e.parts,(id,"true"),0)]
        e.bools = (id,ctorids[1],ctorids[2])
    end
end

function iotastep(e::ExportEnv,v::VApp,@nospecialize(majorView::Value)=whnf(e,v.arg))::Union{Nothing,Value}
    head = v.head
    head isa VConst || return nothing
    r = get(e.recursors,head.name,nothing)
    isnothing(r) && return nothing
    prefix = r.nparams+r.nmotives+r.nminors
    v.arity == prefix+r.nindices+1 || return nothing
    major = v.arg
    if majorView isa VNat
        _,z,s = e.nat
        ctor = VConst(iszero(majorView.value) ? z : s,NOLEVELS)
        fields = iszero(majorView.value) ? Value[] : Value[VNat(majorView.value-1)]
    else
        ctor,fields = spine(majorView)
    end
    rule = ctor isa VConst ? get(r.rules,ctor.name,nothing) : nothing
    if isnothing(rule)
        length(r.rules) == 1 || return nothing
        # A nested auxiliary recursor can also eliminate a neutral structure.
        # Its constructor fields are the projections of the major premise.
        # Indexed K is restricted to the parameter-only constructor, and its
        # instantiated result must match the major premise's indices.
        ty = neutraltype(e,major)
        isnothing(ty) && return nothing
        family,params = spine(whnf(e,ty))
        family isa VConst || return nothing
        st = get(e.structures,family.name,nothing)
        isnothing(st) && return nothing
        st.recursive && return nothing
        rule = get(r.rules,st.ctor,nothing)
        isnothing(rule) && return nothing
        if st.indexed
            r.nmotives == 1 && r.k || return nothing
            cd = e.declarations[st.ctor]
            t = evaluate(e,cd.ty,Scope(nothing,cd.params,family.levels))
            for x in @view params[1:st.nparams]
                t = enter(e,t,x)
            end
            compareval(e,t,ty,0) || return nothing
        elseif !r.k && ueq(e.universes,valuesort(e,whnf(e,ty)),ZERO)
            return nothing
        end
        fields = Vector{Value}(undef,st.nparams + st.nfields)
        copyto!(fields,1,params,1,st.nparams)
        for i in 1:st.nfields
            fields[st.nparams+i] = VProj(family.name,i-1,major)
        end
    end
    isnothing(rule) && return nothing
    n,rhs,ctorparams = rule.nfields,rule.rhs,rule.ctorparams
    length(fields) == ctorparams+n || return nothing
    # The declaration checker established this minor and each induction
    # hypothesis on fresh symbolic fields. Reuse the original recursor
    # prefix so a discarded hypothesis never evaluates its major premise.
    if !isnothing(rule.recursivefields)
        val = spinearg(v,rule.minor)
        for i in ctorparams+1:length(fields)
            val = applyval(e,val,fields[i])
        end
        for i in rule.recursivefields
            val = applyval(e,val,applyval(e,v.fn,fields[ctorparams+i]))
        end
        return val
    end
    d = e.declarations[head.name]
    val = evaluate(e,rhs,Scope(nothing,d.params,head.levels))
    if prefix > 0
        part = v
        for _ in 1:v.arity-prefix
            part = part.fn::VApp
        end
        val = applyspine(e,val,part)
    end
    applied(e,val,@view fields[ctorparams+1:end])
end
