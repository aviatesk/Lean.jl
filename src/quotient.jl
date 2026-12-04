# Match the four primitive signatures against their mathematical telescopes.
# Fresh locals have identity, so dependent codomains must use the right binder.
function quotient!(e,d)
    kind = d["kind"]
    kind in ("type","ctor","lift","ind") || reject("unknown quotient kind")
    qid = get(e.parts,(Int32(1),"Quot"),0)
    label = kind == "ctor" ? "mk" : kind
    expected = kind == "type" ? qid : get(e.parts,(qid,label),0)
    id = name(e,d["name"])
    id == expected && !haskey(e.declarations,id) || reject("incorrect quotient name")
    ps = names(e,d["levelParams"])
    length(ps) == (kind == "lift" ? 2 : 1) && allunique(ps) && !(1 in ps) ||
        reject("incorrect quotient universe parameters")
    us = Int32[universe!(e.universes,LParam,p) for p in ps]
    u = us[1]
    prop = VSort(ZERO)
    localvar(ty) = VVar(0,ty)
    same(a,b) = rigid(e,a,b) || reject("incorrect quotient signature")
    function binder(t,dom)
        x = localvar(dom)
        x,peel(e,t,x)
    end
    # Only the validated equality inductive with refl : Eq A a a can
    # discharge the relation-respect hypothesis for Quot.lift.
    eq = get(e.parts,(Int32(1),"Eq"),0)
    st = get(e.structures,eq,nothing)
    !isnothing(st) && st.indexed && st.nfields == 0 && st.nparams == 2 &&
        st.ctor == get(e.parts,(eq,"refl"),0) || reject("missing standard equality")
    ed = e.declarations[eq]
    length(ed.params) == 1 || reject("invalid equality universes")
    eqty = evaluate(e,ed.ty,Scope(nothing,ed.params,[u]))
    A,eqty = binder(eqty,VSort(u))
    x,eqty = binder(eqty,A)
    _,eqty = binder(eqty,A)
    same(eqty,prop)
    cd = e.declarations[st.ctor]
    cty = evaluate(e,cd.ty,Scope(nothing,cd.params,[u]))
    same(peel(e,peel(e,cty,A),x),applied(e,VConst(eq,[u]),(A,x,x)))

    kind == "type" || haskey(e.quot,"type") || reject("missing Quot")
    kind in ("type","ctor") || haskey(e.quot,"ctor") || reject("missing Quot.mk")
    s = Scope(nothing,ps,us)
    expr = term(e,d["type"])
    sortof(e,expr,s)
    A,cur = binder(evaluate(e,expr,s),VSort(u))
    cur isa VBinder && cur.pi || reject("missing quotient relation")
    r = localvar(cur.dom)
    _,rel = binder(r.ty,A)
    _,rel = binder(rel,A)
    same(rel,prop)
    cur = enter(e,cur,r)
    q = applied(e,VConst(qid,[u]),(A,r))
    if kind == "type"
        lifted = universe!(e.universes,LMax,universe!(e.universes,LSucc,ZERO),u)
        rigid(e,cur,VSort(u)) || same(cur,VSort(lifted))
    elseif kind == "ctor"
        _,cur = binder(cur,A)
        same(cur,q)
    elseif kind == "lift"
        v = us[2]
        B,cur = binder(cur,VSort(v))
        cur isa VBinder && cur.pi || reject("missing quotient function")
        f = localvar(cur.dom)
        _,cod = binder(f.ty,A)
        same(cod,B)
        cur = enter(e,cur,f)
        cur isa VBinder && cur.pi || reject("missing quotient compatibility proof")
        h = localvar(cur.dom)
        a,hTy = binder(h.ty,A)
        b,hTy = binder(hTy,A)
        _,hTy = binder(hTy,applied(e,r,(a,b)))
        same(hTy,applied(e,VConst(eq,[v]),(B,applyval(e,f,a),applyval(e,f,b))))
        _,cur = binder(enter(e,cur,h),q)
        same(cur,B)
    else
        cur isa VBinder && cur.pi || reject("missing quotient motive")
        p = localvar(cur.dom)
        _,cod = binder(p.ty,q)
        same(cod,prop)
        cur = enter(e,cur,p)
        cur isa VBinder && cur.pi || reject("missing quotient minor premise")
        h = localvar(cur.dom)
        a,result = binder(h.ty,A)
        same(result,applyval(e,p,applied(e,VConst(e.quot["ctor"],[u]),(A,r,a))))
        x,result = binder(enter(e,cur,h),q)
        same(result,applyval(e,p,x))
    end
    e.declarations[id] = Declaration(ps,expr,0)
    e.quot[kind] = id
end
