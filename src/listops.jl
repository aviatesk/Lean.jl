# The same right-hand side is evaluated on generic variables for certification
# and on actual constructor fields during reduction.
function listrhs(e::ExportEnv,r::ListRule,v::VApp,l::VApp,outlevels)::Value
    lname = (l.head::VConst).name
    empty = lname == r.nil
    vfn = v.fn::VApp
    if r.op === :foldr
        empty && return vfn.arg
        fn = (vfn.fn::VApp).arg
        return applyval(e,applyval(e,fn,(l.fn::VApp).arg),applyval(e,vfn,l.arg))
    end
    result = applyval(e,VConst(lname,outlevels),(vfn.fn::VApp).arg)
    empty && return result
    hd = applyval(e,vfn.arg,(l.fn::VApp).arg)
    tl = applyval(e,v.fn,l.arg)
    applyval(e,applyval(e,result,hd),tl)
end

function listconstructor(r,@nospecialize(l::Value),u)::Bool
    l isa VApp || return false
    l.head isa VConst || return false
    h = l.head::VConst
    length(h.levels) == 1 && only(h.levels) == u &&
        (h.name == r.nil && l.arity == 1 || h.name == r.cons && l.arity == 3)
end

function knownlist(e::ExportEnv,r,@nospecialize(arg::Value),u,strict::Bool)::Union{Nothing,VApp}
    v = force(arg)
    listconstructor(r,v,u) && return v::VApp
    strict && e.whnfdepth < 32 || return nothing
    v = whnf(e,v)
    listconstructor(r,v,u) ? v::VApp : nothing
end

function liststep(e::ExportEnv,r::ListRule,v::VApp,h::VConst,strict::Bool=false)::Union{Nothing,Value}
    l = knownlist(e,r,v.arg,h.levels[1],strict)
    isnothing(l) && return nothing
    ls = r.op === :foldr || h.levels[1] == h.levels[2] ? (l.head::VConst).levels : Int32[h.levels[2]]
    listrhs(e,r,v,l,ls)
end

# The n-th function prefix of a checked application spine.
function spineprefix(v::VApp,n::Int)::VApp
    for _ in 1:n
        v = v.fn::VApp
    end
    v
end
function ziprhs(e::ExportEnv,r::ZipRule,v::VApp,x::VApp,y::VApp,zlevels,xc::Bool,yc::Bool)::Value
    prefix = spineprefix(v,2)
    resulttype = spineprefix(prefix,1).arg
    ctor = VConst(xc || yc ? r.cons : r.nil,zlevels)
    out = applyval(e,ctor,resulttype)
    xc || yc || return out
    a,b = spineprefix(prefix,3).arg,spineprefix(prefix,2).arg
    first = applyval(e,VConst(xc ? r.some : r.none,(x.head::VConst).levels),a)
    second = applyval(e,VConst(yc ? r.some : r.none,(y.head::VConst).levels),b)
    xc && (first = applyval(e,first,spineprefix(x,1).arg))
    yc && (second = applyval(e,second,spineprefix(y,1).arg))
    hd = applyval(e,applyval(e,prefix.arg,first),second)
    tl = applyval(e,applyval(e,prefix,xc ? x.arg : x),yc ? y.arg : y)
    applyval(e,applyval(e,out,hd),tl)
end

casebit(xc,yc) = UInt8(1) << (2*Int(xc) + Int(yc))

function zipstep(e::ExportEnv,r::ZipRule,v::VApp,h::VConst,strict::Bool=false)::Union{Nothing,Value}
    x = knownlist(e,r,spineprefix(v,1).arg,h.levels[1],strict)
    isnothing(x) && return nothing
    y = knownlist(e,r,v.arg,h.levels[2],strict)
    isnothing(y) && return nothing
    xh,yh = x.head::VConst,y.head::VConst
    xc,yc = xh.name == r.cons,yh.name == r.cons
    iszero(r.cases & casebit(xc,yc)) && return nothing
    w = h.levels[3]
    ls = w == h.levels[1] ? xh.levels : w == h.levels[2] ? yh.levels : Int32[w]
    ziprhs(e,r,v,x,y,ls,xc,yc)
end

# A name selects a candidate. Check the polymorphic telescope, constructor
# types and conversion on fresh variables before publishing any equation.
function unaryctors(e::ExportEnv,id)
    fam = get(e.families,id,nothing)
    isnothing(fam) && return nothing
    fam[1] == 1 && fam[2] == 0 && length(fam[3]) == 2 || return nothing
    all(length(e.declarations[c].params) == 1 for c in (id,fam[3]...)) || return nothing
    fam[3]
end

function decltype(e::ExportEnv,id,levels)
    d = e.declarations[id]
    evaluate(e,d.ty,Scope(nothing,d.params,levels))
end

function listctortypes(e::ExportEnv,ctors,levels,a,x,xs)
    nil,cons = ctors
    rigid(e,peel(e,decltype(e,nil,levels),a),xs.ty) &&
        rigid(e,peel(e,peel(e,peel(e,decltype(e,cons,levels),a),x),xs),xs.ty)
end

function checklist(e::ExportEnv,id,list,ctors,us,op)
    arity = op === :map ? 4 : 5
    args,t = telescope(e,decltype(e,id,us),arity,Ref(0))
    a,b,f = args[1],args[2],args[3]
    l = last(args)
    ls,ks = Int32[us[1]],Int32[us[2]]
    for (i,ty) in enumerate((a,b))
        rigid(e,ty.ty,VSort(universe!(e.universes,LSucc,us[i]))) || return nothing
    end
    rigid(e,l.ty,applyval(e,VConst(list,ls),a)) || return nothing
    x = VVar(8,a)
    cod = peel(e,whnf(e,f.ty),x)
    if op === :map
        rigid(e,cod,b) && rigid(e,t,applyval(e,VConst(list,ks),b)) || return nothing
    else
        z = args[4]
        rigid(e,z.ty,b) && rigid(e,peel(e,cod,z),b) && rigid(e,t,b) || return nothing
    end
    listctortypes(e,ctors,ls,a,x,l) || return nothing
    nil,cons = ctors
    rule = ListRule(op,arity,nil,cons)
    prefix = applied(e,VConst(id,us),@view args[1:end-1])
    empty = applyval(e,VConst(nil,ls),a)
    nonempty = applied(e,VConst(cons,ls),(a,x,l))
    for major in (empty,nonempty)
        lhs = applyval(e,prefix,major)
        rigid(e,lhs,listrhs(e,rule,lhs,major,ks)) || return nothing
    end
    rule
end

function checkzip(e::ExportEnv,id,list,ctors,us)
    option = get(e.parts,(Int32(1),"Option"),Int32(0))
    options = unaryctors(e,option)
    isnothing(options) && return nothing
    nil,cons = ctors
    none,some = options
    levels = [Int32[u] for u in us]
    args,t = telescope(e,decltype(e,id,us),6,Ref(0))
    a,b,c,f,xs,ys = args
    at(n,i,ty) = applyval(e,VConst(n,levels[i]),ty)
    for (i,ty) in enumerate((a,b,c))
        rigid(e,ty.ty,VSort(universe!(e.universes,LSucc,us[i]))) || return nothing
    end
    rigid(e,xs.ty,at(list,1,a)) && rigid(e,ys.ty,at(list,2,b)) && rigid(e,t,at(list,3,c)) || return nothing
    first,second = VVar(7,at(option,1,a)),VVar(8,at(option,2,b))
    rigid(e,peel(e,peel(e,whnf(e,f.ty),first),second),c) || return nothing
    x,y = VVar(9,a),VVar(10,b)
    listctortypes(e,ctors,levels[1],a,x,xs) || return nothing
    rigid(e,peel(e,decltype(e,none,levels[1]),a),first.ty) || return nothing
    rigid(e,peel(e,peel(e,decltype(e,some,levels[1]),a),x),first.ty) || return nothing
    prefix = applied(e,VConst(id,us),(a,b,c,f))
    emptyA,emptyB = at(nil,1,a),at(nil,2,b)
    consA,consB = applied(e,at(cons,1,a),(x,xs)),applied(e,at(cons,2,b),(y,ys))
    candidate = ZipRule(nil,cons,none,some,0)
    mask = UInt8(0)
    for (xc,l) in ((false,emptyA),(true,consA)), (yc,m) in ((false,emptyB),(true,consB))
        e.betas,e.fuel = 4096,1024
        lhs = applyval(e,applyval(e,prefix,l),m)
        depth = e.convdepth
        ok = try
            rigid(e,lhs,ziprhs(e,candidate,lhs,l,m,levels[3],xc,yc))
        catch ex
            e.convdepth = depth
            ex isa Verdict || rethrow()
            false
        end
        ok && (mask |= casebit(xc,yc))
    end
    iszero(mask) ? nothing : ZipRule(nil,cons,none,some,mask)
end

function certifylist!(e::ExportEnv,id)
    list, label = e.components[id]
    e.components[list] == (Int32(1),"List") || return
    op = if label == "map"
        :map
    elseif label == "foldr"
        :foldr
    elseif label == "get!Internal"
        :index
    elseif label == "zipWithAll"
        :zipWithAll
    else
        return
    end
    d = e.declarations[id]
    length(d.params) == (op === :zipWithAll ? 3 : op === :index ? 1 : 2) || return
    ctors = unaryctors(e,list)
    isnothing(ctors) && return
    beta,fuel,depth = e.betas,e.fuel,e.convdepth
    e.betas,e.fuel = 4096,1024
    try
        us = Int32[universe!(e.universes,LParam,p) for p in d.params]
        rule = if op === :index
            checkindex(e,id,list,ctors,us)
        elseif op === :zipWithAll
            checkzip(e,id,list,ctors,us)
        else
            checklist(e,id,list,ctors,us,op)
        end
        isnothing(rule) || (e.listrules[id] = rule)
    catch ex
        ex isa Verdict || rethrow()
    finally
        e.betas,e.fuel,e.convdepth = beta,fuel,depth
    end
    nothing
end

function checkindex(e::ExportEnv,id,list,ctors,us)
    nat,z,sc = e.nat
    nat == 0 && return nothing
    args,t = telescope(e,decltype(e,id,us),4,Ref(0))
    a,inst,l,i = args
    rigid(e,a.ty,VSort(universe!(e.universes,LSucc,only(us)))) || return nothing
    rigid(e,l.ty,applyval(e,VConst(list,us),a)) || return nothing
    rigid(e,i.ty,VConst(nat,NOLEVELS)) && rigid(e,t,a) || return nothing
    x = VVar(9,a)
    listctortypes(e,ctors,us,a,x,l) || return nothing
    prefix = applied(e,VConst(id,us),(a,inst))
    cons = applied(e,VConst(ctors[2],us),(a,x,l))
    at(v,n) = applied(e,prefix,(v,n))
    rigid(e,at(cons,VConst(z,NOLEVELS)),x) || return nothing
    rigid(e,at(cons,VApp(VConst(sc,NOLEVELS),i)),at(l,i)) || return nothing
    IndexRule(ctors...)
end
function listindex(e::ExportEnv,r::IndexRule,v::VApp,h::VConst,strict::Bool)::Union{Nothing,Value}
    u = only(h.levels)
    l = knownlist(e,r,spineprefix(v,1).arg,u,strict)
    isnothing(l) && return nothing
    (l.head::VConst).name == r.cons || return nothing
    n = force(v.arg)
    i = n isa VNat ? n.value : closedarg(e,n,32) ? speculate(numeral,e,n) : nothing
    i === false && return nothing
    isnothing(i) && return nothing
    0 <= i <= 4096 || return nothing
    cell = l
    k = Int(i)
    while k > 0
        tail = cell.arg
        k -= 1
        cell = knownlist(e,r,tail,u,strict)
        if isnothing(cell) || (cell.head::VConst).name != r.cons
            # Nil and neutral tails retain the original function and default.
            return applyval(e,applyval(e,spineprefix(v,2),tail),VNat(k))
        end
    end
    spineprefix(cell,1).arg
end
