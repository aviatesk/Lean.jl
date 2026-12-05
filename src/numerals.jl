# Most exported literals and kernel arithmetic fit in a word. Preserve exact
# arithmetic across the word boundary and promote only when necessary.
natadd(x,y) = x+y
function natadd(x::UInt64,y::UInt64)
    n,overflow = Base.add_with_overflow(x,y)
    overflow ? BigInt(x)+y : n
end
natmul(x,y) = x*y
function natmul(x::UInt64,y::UInt64)
    n,overflow = Base.mul_with_overflow(x,y)
    overflow ? BigInt(x)*y : n
end

function numeral(e::ExportEnv,@nospecialize(v::Value))::Union{Nothing,UInt64,BigInt}
    _,z,s = e.nat
    n = 0
    while true
        v = whnf(e,v)
        v isa VNat && return iszero(n) ? v.value : natadd(v.value,UInt64(n))
        v isa VConst && v.name == z && return UInt64(n)
        v isa VApp || return nothing
        succ = v.fn
        succ isa VConst || return nothing
        succ.name == s || return nothing
        v = v.arg
        n += 1
    end
end

# Separate a bounded, concrete successor suffix from its arbitrary base.
# Stop at a named constant so a shared expensive definition stays folded.
function natoffset(e::ExportEnv,@nospecialize(v::Value))
    n = 0
    steps = 0
    while steps < 32
        v = force(v)
        v isa VApp || break
        h = v.head
        if h isa VConst && h.name == e.nat[3] && v.arity == 1
            n += 1
            v = v.arg
        elseif h isa VConst && v.arity == 2 && get(e.native,h.name,:none) === :add
            m = numeral(e,v.arg)
            isnothing(m) && return nothing
            m > 4096 && return nothing
            n += Int(m)
            v = (v.fn::VApp).arg
        else
            next = unfold(e,v)
            isnothing(next) && break
            v = next
        end
        steps += 1
    end
    (v,n)
end
function sameoffset(e::ExportEnv,@nospecialize(a::Value),@nospecialize(b::Value))
    a0 = natoffset(e,a)
    isnothing(a0) && return nothing
    b0 = natoffset(e,b)
    isnothing(b0) && return nothing
    x,n = a0
    y,m = b0
    # Nat.add was certified at zero and successor. Equal bases give equal
    # iterates exactly when the two finite successor counts agree.
    fastsame(e,x,y,6) || return nothing
    Some(n == m)
end

function stringops!(e::ExportEnv)
    isempty(e.stringops) || return
    function findpath(xs...)
        id = Int32(1)
        for x in xs
            id = get(e.parts,(id,x),Int32(0))
        end
        haskey(e.declarations,id) || decline("missing string literal primitive")
        id
    end
    string,chars,list = findpath("String"),findpath("Char"),findpath("List")
    nil,cons = findpath("List","nil"),findpath("List","cons")
    ofnat,oflist = findpath("Char","ofNat"),findpath("String","ofList")
    nat = first(e.nat)
    nat != 0 || decline("string literal without validated Nat")
    function ty(i,us)
        d = e.declarations[i]
        length(d.params) == length(us) || reject("incorrect string primitive universes")
        evaluate(e,d.ty,Scope(nothing,d.params,us))
    end
    star = VSort(universe!(e.universes,LSucc,ZERO))
    empty,us = Int32[],[ZERO]
    same(a,b) = rigid(e,a,b) || reject("incorrect string primitive type")
    same(ty(string,empty),star)
    same(ty(chars,empty),star)
    char = VConst(chars,empty)
    function specialize(t,arg,dom)
        t isa VBinder || reject("expected a string primitive function")
        t.pi || reject("expected a string primitive function")
        same(t.dom,dom)
        enter(e,t,arg)
    end
    listchar = VApp(VConst(list,us),char)
    same(specialize(ty(list,us),char,star),star)
    same(specialize(ty(nil,us),char,star),listchar)
    c = specialize(ty(cons,us),char,star)
    c = specialize(c,VVar(0,char),char)
    same(specialize(c,VVar(0,listchar),listchar),listchar)
    same(specialize(ty(ofnat,empty),VVar(0,VConst(nat,empty)),VConst(nat,empty)),char)
    same(specialize(ty(oflist,empty),VVar(0,listchar),listchar),VConst(string,empty))
    append!(e.stringops,[string,chars,nil,cons,ofnat,oflist])
end

function expandstring(e::ExportEnv,text)
    stringops!(e)
    _,chars,nil,cons,ofnat,oflist = e.stringops
    char = VConst(chars,NOLEVELS)
    xs = VApp(VConst(nil,[ZERO]),char)
    pushchar = VApp(VConst(cons,[ZERO]),char)
    for c in Iterators.reverse(text)
        x = VApp(VConst(ofnat,NOLEVELS),VNat(BigInt(UInt32(c))))
        xs = VApp(VApp(pushchar,x),xs)
    end
    VApp(VConst(oflist,NOLEVELS),xs)
end

# A term under a binder can still compute to a literal when a saturated
# definition ignores its arguments. Use the checked lambda body and its
# universe substitution to distinguish that case from a neutral variable.
function numericarg(e::ExportEnv,@nospecialize(v::Value))::Bool
    closedarg(e,v,128) && return true
    app = force(v)
    app isa VNat && return true
    app isa VApp || return false
    head = app.head
    head isa VConst || return false
    !isnothing(app.normal) && return app.normal isa VNat
    d = e.declarations[head.name]
    id = d.body
    id == 0 && return false
    for _ in 1:app.arity
        n = e.nodes[id]
        n.tag == Lam || return false
        id = n.b
    end
    e.nodes[id].tag == NatLit || return false
    app.normal = evaluate(e,id,Scope(nothing,d.params,head.levels))
    true
end

# Recover the successor count from the compiled recursor for addition.
# Derive its projection and recursor prefix by unfolding the certified add
# on fresh variables. Match every argument of the prefix, including motives
# and minor premises, before using the literal major premise as an offset.
function projectedoffset(e::ExportEnv,term::VApp)
    proj = term.head::VProj
    rec = force(proj.source)
    rec isa VApp || return nothing
    rechead = rec.head
    rechead isa VConst || return nothing
    haskey(e.recursors,rechead.name) || return nothing
    n = force(rec.arg)
    n isa VNat || return nothing
    n.value >= 8 || return nothing
    add = get(e.parts,(e.nat[1],"add"),Int32(0))
    get(e.native,add,:none) === :add || return nothing
    dom = VConst(e.nat[1],NOLEVELS)
    x,y = VVar(0,dom),VVar(1,dom)
    v = VApp(VApp(VConst(add,NOLEVELS),x),y)
    for _ in 1:8
        if v isa VApp && v.arity == 1 && v.head isa VProj
            p = v.head::VProj
            p.name == proj.name && p.index == proj.index && force(v.arg) === x || return nothing
            r = whnf(e,p.source)
            if r isa VApp && force(r.arg) === y && fastsame(e,r.fn,rec.fn,8)
                return n.value
            end
            return nothing
        end
        v = unfold(e,v)
        isnothing(v) && return nothing
    end
    nothing
end

function issucc(e::ExportEnv,@nospecialize(v::Value))::Bool
    v isa VApp || return false
    v.arity == 1 || return false
    h = v.head
    h isa VConst && h.name == e.nat[3]
end

# Cancel the same successor steps on both sides of a certified comparison.
# A neutral remainder is compared using the original operation.
function canceloffset(e::ExportEnv,call::VApp)
    left,right = force((call.fn::VApp).arg),force(call.arg)
    literal_on_right = right isa VNat || (!(left isa VNat) && issucc(e,left))
    lit,term = literal_on_right ? (right,left) : (left,right)
    nlit = lit isa VNat ? lit.value :
        issucc(e,term) && numericarg(e,lit) ? numeral(e,lit) : nothing
    isnothing(nlit) && return nothing
    nlit >= 8 || return nothing
    suffix = 0
    for _ in 1:16
        term = force(term)
        term isa VApp || return nothing
        h = term.head
        if issucc(e,term)
            suffix += 1
            term = term.arg
            continue
        elseif term.arity == 2 && h isa VConst && get(e.native,h.name,:none) === :add
            n = numeral(e,term.arg)
            base = (term.fn::VApp).arg
        elseif term.arity == 1 && h isa VProj
            n = projectedoffset(e,term)
            base = term.arg
        else
            term = unfold(e,term)
            isnothing(term) && return nothing
            continue
        end
        isnothing(n) && return nothing
        suffix <= nlit && 0 < n <= nlit-suffix || return nothing
        rest = VNat(nlit-suffix-n)
        args = literal_on_right ? (base,rest) : (rest,base)
        return applied(e,call.head,args)
    end
    nothing
end

function nativeop(e::ExportEnv,op,@nospecialize(a::Value),@nospecialize(b::Value))::Union{Nothing,Value}
    numericarg(e,a) && numericarg(e,b) || return nothing
    x = numeral(e,a)
    isnothing(x) && return nothing
    y = numeral(e,b)
    isnothing(y) && return nothing
    computeop(e,op,x,y)
end

function computeop(e::ExportEnv,op,x,y)::Value
    if op === :add
        return VNat(natadd(x,y))
    elseif op === :mul
        return VNat(natmul(x,y))
    elseif op === :sub
        return VNat(x > y ? x-y : UInt64(0))
    elseif op === :pow
        x <= 1 && return VNat(iszero(y) ? UInt64(1) : x)
        bits = ndigits(x,base=2)
        y <= div(8_000_000,bits) || decline("numeral allocation limit")
        x isa UInt64 && y <= div(64,bits) && return VNat(x^Int(y))
        return VNat(BigInt(x)^Int(y))
    elseif op === :shiftLeft
        x == 0 && return VNat(UInt64(0))
        bits = ndigits(x,base=2)
        y <= 8_000_000-bits || decline("numeral allocation limit")
        x isa UInt64 && y <= 64-bits && return VNat(x << Int(y))
        return VNat(BigInt(x) << Int(y))
    elseif op === :shiftRight
        return VNat(y >= ndigits(x,base=2) ? UInt64(0) : x >> Int(y))
    elseif op === :div
        return VNat(iszero(y) ? UInt64(0) : div(x,y))
    elseif op === :mod
        return VNat(iszero(y) ? x : mod(x,y))
    elseif op === :gcd
        return VNat(gcd(x,y))
    elseif op === :land
        return VNat(x & y)
    elseif op === :lor
        return VNat(x | y)
    elseif op === :xor
        return VNat(xor(x,y))
    end
    op in (:beq,:ble) || error("unknown native numeral operation")
    _,f,t = e.bools
    VConst((op === :beq ? x == y : x <= y) ? t : f,NOLEVELS)
end

function closedarg(e::ExportEnv,@nospecialize(v::Value),budget::Int)::Bool
    v isa Union{VConst,VNat,VString,VSort} && return true
    v isa EquivValue || return false
    v.ground && return true
    budget <= 0 && return false
    ground = closednode(e,v,budget)
    ground && (v.ground = true)
    ground
end
function closednode(e::ExportEnv,@nospecialize(v::EquivValue),budget::Int)::Bool
    v isa VApp && return closedarg(e,v.fn,budget-1) && closedarg(e,v.arg,budget-1)
    v isa VProj && return closedarg(e,v.source,budget-1)
    if v isa Delayed
        id,ctx,skip = v.expr,v.scope.ctx,0
    else
        closedarg(e,v.dom,budget-1) || return false
        id,ctx,skip = v.closure.body,v.closure.scope.ctx,1
    end
    for i in 1:e.facts[id].support-skip
        isnothing(ctx) && return false
        if e.facts[id].support > 63 || !iszero((e.facts[id].mask >> (i-1+skip)) & 1)
            closedarg(e,ctx.val,budget-1) || return false
        end
        ctx = outerbinding(ctx)
    end
    true
end

# Establish the defining equations on symbolic arguments. This enables native
# computation only for the checked implementation of the operation, even if
# the input gives an unrelated definition the same name and type.
function certifyop!(e::ExportEnv,id)
    nat,zero,succ = e.nat
    nat == 0 && return
    parent, label = e.components[id]
    parent == nat || return
    label in ("add","mul","pow","sub","beq","ble","shiftLeft") || return
    op = Symbol(label)
    d = e.declarations[id]
    isempty(d.params) || return
    c(i) = VConst(i,NOLEVELS)
    z = c(zero)
    s(x) = VApp(c(succ),x)
    f(a,b) = VApp(VApp(c(id),a),b)
    x,y = VVar(0,c(nat)),VVar(1,c(nat))
    eq(a,b) = compareval(e,a,b,2)
    old,depth = e.fuel,e.convdepth
    e.fuel = 40_000
    try
        ty = evaluate(e,d.ty,Scope(nothing,Int32[],Int32[]))
        cod = peel(e,peel(e,ty,x),y)
        bool,fid,tid = e.bools
        result = op in (:beq,:ble) ? bool : nat
        result != 0 && rigid(e,cod,c(result)) || return
        ok = if op === :add
            eq(f(x,z),x) && eq(f(x,s(y)),s(f(x,y)))
        elseif op in (:mul,:pow)
            lower = op === :mul ? :add : :mul
            g = get(e.parts,(nat,String(lower)),0)
            get(e.native,g,:none) == lower || return
            eq(f(x,z),op === :mul ? z : s(z)) &&
                (eq(f(x,s(y)),VApp(VApp(c(g),f(x,y)),x)) ||
                 eq(f(x,s(y)),VApp(VApp(c(g),x),f(x,y))))
        elseif op === :sub
            p = get(e.parts,(nat,"pred"),0)
            haskey(e.declarations,p) || return
            pred(v) = VApp(c(p),v)
            pt = evaluate(e,e.declarations[p].ty,Scope(nothing,Int32[],Int32[]))
            isempty(e.declarations[p].params) && rigid(e,peel(e,pt,x),c(nat)) &&
                eq(pred(z),z) && eq(pred(s(x)),x) && eq(f(x,z),x) &&
                eq(f(x,s(y)),pred(f(x,y)))
        elseif op === :shiftLeft
            mul = get(e.parts,(nat,"mul"),0)
            get(e.native,mul,:none) == :mul || return
            eq(f(x,z),x) && eq(f(x,s(y)),f(VApp(VApp(c(mul),VNat(BigInt(2))),x),y))
        else
            eq(f(z,z),c(tid)) && eq(f(z,s(y)),c(op === :ble ? tid : fid)) &&
                eq(f(s(x),z),c(fid)) && eq(f(s(x),s(y)),f(x,y))
        end
        ok && (e.native[id] = op)
    catch err
        err isa Verdict || rethrow()
    finally
        e.fuel,e.convdepth = old,depth
    end
end

# Convert only checked Int constructors. Magnitudes up to UInt64 fit in
# Int128 on either side of zero (negSucc n denotes -(n+1)).
function signednumber(e::ExportEnv,v::Value)::Union{Nothing,Int128,BigInt}
    Base.@nospecialize v
    v = force(v)
    if !intconstructor(e,v)
        closedarg(e,v,32) || return nothing
        v = whnf(e,v)
    end
    intconstructor(e,v) || return nothing
    app = v::VApp
    numericarg(e,app.arg) || return nothing
    n = numeral(e,app.arg)
    isnothing(n) && return nothing
    m = n isa UInt64 ? Int128(n) : n
    (app.head::VConst).name == e.intctors[1] ? m : -m-1
end
function intconstructor(e::ExportEnv,@nospecialize(v::Value))::Bool
    v isa VApp || return false
    v.arity == 1 || return false
    h = v.head
    h isa VConst && h.name in e.intctors
end
function signedop(e::ExportEnv,v::VApp,op::Symbol)::Union{Nothing,Value}
    e.whnfdepth > 32 && return nothing
    unary = op === :neg
    v.arity == (unary ? 1 : 2) || return nothing
    x = signednumber(e,unary ? v.arg : (v.fn::VApp).arg)
    isnothing(x) && return nothing
    z = if unary
        -x
    else
        y = signednumber(e,v.arg)
        isnothing(y) && return nothing
        if op === :add
            x+y
        elseif op === :sub
            x-y
        elseif op === :mul
            if x isa Int128 && y isa Int128
                m,overflow = Base.mul_with_overflow(x,y)
                overflow ? BigInt(x)*y : m
            else
                x*y
            end
        else
            error("unknown native integer operation")
        end
    end
    ctor = e.intctors[z < 0 ? 2 : 1]
    applyval(e,VConst(ctor,NOLEVELS),VNat(z < 0 ? -(z+1) : z))
end
