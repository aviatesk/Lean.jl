const NOLEVELS = Int32[]
struct VSmallNat <: Value
    value::UInt64
end
struct VBigNat <: Value
    value::BigInt
end
# A concrete union keeps numeral tests free of runtime subtype queries.
const VNat = Union{VSmallNat,VBigNat}
VNat(n::UInt64) = VSmallNat(n)
VNat(n::Integer) = 0 <= n <= typemax(UInt64) ? VSmallNat(UInt64(n)) : VBigNat(BigInt(n))
struct VString <: Value
    text::String
end
struct VSort <: Value
    level::Int32
end
mutable struct VVar <: Value
    depth::Int
    ty::Value
end
struct VConst <: Value
    name::Int32
    levels::Vector{Int32}
end
mutable struct VApp <: Value
    fn::Value
    arg::Value
    head::Value
    normal::Union{Nothing,Value}
    arity::Int32
    equivalent::Union{Nothing,Value}
    ground::Bool
end
VApp(f,x,h,n,a,g) = VApp(f,x,h,n,a,nothing,g)
function VApp(f,x)
    if f isa VApp
        f.arity == typemax(Int32) && decline("application arity limit")
        return VApp(f,x,f.head,nothing,f.arity+Int32(1),false)
    end
    VApp(f,x,f,nothing,Int32(1),false)
end
headval(@nospecialize(v::Value))::Value = v isa VApp ? v.head : v
mutable struct VProj <: Value
    name::Int32
    index::Int32
    source::Value
    normal::Union{Nothing,Value}
    equivalent::Union{Nothing,Value}
    ground::Bool
end
VProj(n,i,v) = VProj(n,i,v,nothing,nothing,false)
depth(::Nothing) = 0
depth(ctx::Binding) = ctx.depth
bind(ctx, val, ty) = Binding(val, ty, ctx, depth(ctx)+1)
# Sibling binders can use the same generic variable under the exact same
# parent and domain. Nested binders have a different parent even when their
# types agree. The hash selects a slot and identity checks decide reuse.
function freshbinding(e::ExportEnv,ctx,dom)::Binding
    key = objectid(ctx) ⊻ bitrotate(objectid(dom),17)
    i = 1+Int(key & UInt(length(e.freshbindings)-1))
    prior = @inbounds e.freshbindings[i]
    if !isnothing(prior) && outerbinding(prior) === ctx && prior.ty === dom
        return prior
    end
    isnothing(prior) && push!(e.freshslots,i)
    result = bind(ctx,VVar(depth(ctx),dom),dom)
    @inbounds e.freshbindings[i] = result
    result
end
# Most binder scopes revisit just one shared expression. Allocate the hash
# table on the second distinct key, keeping the common single entry inline.
cached(::Nothing,_) = nothing
function cached(c::LocalCache,id)::Union{Nothing,Value}
    c.id == id && return c.value
    rest = c.rest
    isnothing(rest) && return nothing
    entry = get(rest,id,nothing)
    isnothing(entry) ? nothing : entry.value
end
remember(::Nothing,id,v) = LocalCache(id,v,nothing)
function remember(c::LocalCache,id,@nospecialize(v::Value))
    if c.id == id
        c.value = v
    else
        rest = c.rest
        if isnothing(rest)
            rest = Dict{Int32,ValueEntry}()
            c.rest = rest
        end
        rest[id] = ValueEntry(v)
    end
    c
end
# Descendant lexical scopes share the universe assignment and its interned ID.
const EMPTY_SUBSTITUTION = UniverseSubstitution(NOLEVELS,NOLEVELS,1)
struct Scope
    ctx::Union{Nothing,Binding}
    sub::UniverseSubstitution
end
function Scope(ctx,params::AbstractVector,levels::AbstractVector)
    isempty(params) && isempty(levels) && return Scope(ctx,EMPTY_SUBSTITUTION)
    Scope(ctx,UniverseSubstitution(params,levels,isempty(params) ? 1 : 0))
end
rescope(s,ctx) = Scope(ctx,s.sub)
# A binding can be reused under different universe assignments. Only its
# current substitution owns the cached evaluations, types and thunks.
@inline function localcached(s,field,id)
    isnothing(s.ctx) && return nothing
    c = s.ctx.caches
    isnothing(c) && return nothing
    c.sub !== s.sub && return nothing
    cached(getproperty(c,field),id)
end
@inline function localremember!(s,field,id,value)
    isnothing(s.ctx) && return
    c = s.ctx.caches
    if isnothing(c) || c.sub !== s.sub
        c = ScopeCaches(s.sub,nothing,nothing,nothing)
        s.ctx.caches = c
    end
    setproperty!(c,field,remember(getproperty(c,field),id,value))
end
function substid!(e::ExportEnv,s)
    sub = s.sub
    if sub.id == 0
        sub.id = get!(e.substitutions,(sub.params,sub.levels)) do
            Int32(length(e.substitutions)+2)
        end
    end
    sub.id
end
# Substitution 1 is the empty substitution. A term without universe
# parameters has the same interpretation under every universe substitution.
termsubstid(e::ExportEnv,id,s) = e.facts[id].leveldependent ? substid!(e,s) : Int32(1)
samelevels(e::ExportEnv,id,a,b) = !e.facts[id].leveldependent || a.sub === b.sub ||
    (a.sub.params == b.sub.params && a.sub.levels == b.sub.levels)
mutable struct Delayed <: Value
    env::ExportEnv
    scope::Scope
    result::Union{Nothing,Value}
    expr::Int32
    equivalent::Union{Nothing,Value}
    ground::Bool
end
Delayed(e::ExportEnv,id,s,result) = Delayed(e,s,result,id,nothing,false)
# One method keeps calls on abstract values statically dispatched.
@inline force(@nospecialize(v::Value))::Value = v isa Delayed ? forcedelayed(v) : v
function forcedelayed(v::Delayed)::Value
    result = v.result
    isnothing(result) || return result
    result = evaluate(v.env,v.expr,v.scope)
    v.result = result
    result
end
function delay(e::ExportEnv,id,s::Scope,binderdomain::Bool=false)::Value
    n = e.nodes[id]
    n.tag == Bound && return lookup(s.ctx,n.a).val
    if n.tag in (App,LetTerm,Proj) || (binderdomain && n.tag in (Pi,Lam))
        if e.facts[id].support == 0
            key = (id,termsubstid(e,id,s))
            hit = get(e.delayed,key,nothing)
            isnothing(hit) || return hit
            thunk = Delayed(e,id,isnothing(s.ctx) ? s : rescope(s,nothing),nothing)
            e.delayed[key] = thunk
            return thunk
        elseif e.facts[id].support <= 63
            return capturedvalue(openthunk,e,id,s,e.openthunks)
        elseif e.facts[id].uses == 2
            prior = localcached(s,:delayed,id)
            isnothing(prior) || return prior
            v = Delayed(e,id,s,nothing)
            localremember!(s,:delayed,id,v)
            return v
        end
        return Delayed(e,id,s,nothing)
    end
    evaluate(e,id,s)
end
struct Closure
    scope::Scope
    body::Int32
    infertype::Bool
    Closure(body::Integer,s::Scope,infer::Bool) = new(s,body,infer)
end
mutable struct VBinder <: Value
    dom::Value
    closure::Closure
    lastarg::Union{Nothing,Value}
    lastresult::Union{Nothing,Value}
    pi::Bool
    equivalent::Union{Nothing,Value}
    ground::Bool
end
VBinder(pi,dom,c) = VBinder(dom,c,nothing,nothing,pi,nothing,false)
function lookup(ctx, i)
    isnothing(ctx) && reject("free de Bruijn index")
    i >= ctx.depth && reject("free de Bruijn index")
    for _ in 1:i
        ctx = ctx.link
    end
    ctx::Binding
end

function instantiate(u, id, scope)::Int32
    u.hasparams[id] || return id
    n = u.nodes[id]
    if n.tag == LParam
        i = findfirst(==(n.a), scope.sub.params)
        isnothing(i) && reject("unbound universe parameter")
        return scope.sub.levels[i]
    end
    a = instantiate(u,n.a,scope)
    b = n.tag == LSucc ? 0 : instantiate(u,n.b,scope)
    universe!(u,n.tag,a,b)
end
function constant(e::ExportEnv, n::Node, s::Scope)::VConst
    d = get(e.declarations,n.a,nothing)
    isnothing(d) && reject("undeclared constant $(n.a)")
    levels = e.arguments[n.b]
    length(levels) == length(d.params) || reject("universe arity mismatch")
    isempty(levels) && return VConst(n.a,NOLEVELS)
    # Share the instantiated singleton across constants and scopes.
    if length(levels) == 1
        raw = only(levels)
        u = instantiate(e.universes,raw,s)
        shared = get(e.singlelevels,u,nothing)
        if isnothing(shared)
            shared = u == raw ? levels : Int32[u]
            e.singlelevels[u] = shared
        end
        return VConst(n.a,shared)
    end
    result = levels
    for i in eachindex(levels)
        u = instantiate(e.universes,levels[i],s)
        if u != levels[i]
            result === levels && (result = copy(levels))
            result[i] = u
        end
    end
    VConst(n.a,result)
end
function enter(e::ExportEnv, b::VBinder, arg::Value)::Value
    Base.@nospecialize arg
    c = b.closure
    previous = b.lastresult
    if !isnothing(previous) &&
       (b.lastarg === arg || iszero(e.facts[c.body].mask & 1))
        return previous
    end
    s = if e.facts[c.body].support == 0
        isnothing(c.scope.ctx) ? c.scope : rescope(c.scope,nothing)
    else
        rescope(c.scope,bind(c.scope.ctx,arg,b.dom))
    end
    result = c.infertype ? infer(e,c.body,s,false) : evaluate(e,c.body,s)
    b.lastarg,b.lastresult = arg,result
    result
end
@inline function applicationhash(@nospecialize(v::Value))
    if v isa Union{Delayed,VBinder,VApp,VVar,VProj}
        return UInt(pointer_from_objref(v)) >> 4
    elseif v isa VConst
        return UInt(v.name) * 0x94d049bb133111eb ⊻ (UInt(pointer_from_objref(v.levels)) >> 4)
    elseif v isa VSort
        return UInt(v.level)
    elseif v isa VSmallNat
        return v.value
    end
    objectid(v)
end
function applyval(e::ExportEnv, fn::Value, arg::Value)::Value
    Base.@nospecialize fn arg
    fn = force(fn)
    if fn isa VBinder && !fn.pi
        # Beta evaluation can run without calling unfold on shared lambda DAGs.
        e.betas -= 1
        e.betas >= 0 || decline("beta reduction limit")
        return enter(e,fn,arg)
    end
    # Repeated applications share the weak-head reduction stored on VApp.
    # Pointer identity is checked on every hit, including hash collisions.
    # Both objects in this common pair are mutable. Their aligned addresses
    # suffice to select a slot; only the stored references establish a hit.
    hash = applicationhash(fn) * 0x9e3779b97f4a7c15 ⊻
           bitrotate(applicationhash(arg) * 0xbf58476d1ce4e5b9,25)
    i = 1 + Int(hash & UInt(length(e.applications)-1))
    # Zero marks a vacant slot. A matching tag still needs both identity checks.
    tag = (hash >> 32) % UInt8 | UInt8(1)
    prevtag = @inbounds e.apphashes[i]
    if prevtag == tag
        prior = (@inbounds e.applications[i])::VApp
        prior.fn === fn && prior.arg === arg && return prior
    end
    iszero(prevtag) && push!(e.appslots,i)
    @inbounds e.apphashes[i] = tag
    result = VApp(fn,arg)
    @inbounds e.applications[i] = result
    result
end
# A conversion step exposes one definition so it can meet the opposite
# head. Only the WHNF driver requests further reduction of a matcher major.
function unfold(e::ExportEnv, v::Value, strict=false)::Union{Nothing,Value}
    Base.@nospecialize v
    e.fuel -= 1
    e.fuel > 0 || decline("conversion step limit")
    if v isa Union{VApp,VProj}
        normal = v.normal
        isnothing(normal) || return normal === v ? nothing : normal
        step = reducehead(e,v,strict)
        if !isnothing(step)
            v.normal = step
        elseif !e.speculative
            v.normal = v
        end
        return step
    end
    reducehead(e,v,strict)
end
function reducehead(e::ExportEnv,@nospecialize(v::Value),strict::Bool)::Union{Nothing,Value}
    if v isa Delayed
        return force(v)
    elseif v isa VString
        return expandstring(e,v.text)
    elseif v isa VProj
        src = whnf(e,v.source)
        head = headval(src)
        st = e.structures[v.name]
        head isa VConst && head.name == st.ctor && return spinearg(src,st.nparams+1+v.index)
    elseif v isa VConst
        d = e.declarations[v.name]
        d.body == 0 && return nothing
        return evaluate(e, d.body, Scope(nothing,d.params,v.levels))
    elseif v isa VApp
        head = v.head
        head isa Union{VVar,VSort} && return nothing
        if v.arity == 1 && head isa VConst && head.name == e.nat[3]
            arg = force(v.arg)
            arg isa VNat && return VNat(natadd(arg.value,UInt64(1)))
            arg isa VConst && arg.name == e.nat[2] && return VNat(UInt64(1))
        end
        if head isa VConst && v.arity == 2
            val = nativevalue(e,v)
            isnothing(val) || return val
        end
        if head isa VConst && ((v.arity == 6 && head.name == get(e.quot,"lift",0)) ||
                                (v.arity == 5 && head.name == get(e.quot,"ind",0)))
            _,args = spine(v)
            ctor,fields = spine(whnf(e,last(args)))
            if ctor isa VConst && ctor.name == e.quot["ctor"] && length(fields) == 3
                return applyval(e,args[4],last(fields))
            end
        end
        if head isa VConst
            rec = get(e.recursors,head.name,nothing)
            if !isnothing(rec)
                required = rec.nparams+rec.nmotives+rec.nminors+rec.nindices+1
                if v.arity == required
                    return iotastep(e,v)
                end
                v.arity < required && return nothing
            else
                d = e.declarations[head.name]
                if d.body != 0
                    prefix = v.fn
                    reduced = prefix isa VApp ? prefix.normal : nothing
                    if !isnothing(reduced) && reduced !== prefix
                        return applyval(e,reduced,v.arg)
                    end
                    return unfoldbody(e,v,head,d,strict)
                end
                head.name in values(e.quot) || return nothing
            end
        end
        f = unfold(e,v.fn)
        isnothing(f) || return applyval(e,f,v.arg)
    end
    nothing
end
@inline function whnf(e::ExportEnv,@nospecialize(v::Value))::Value
    (v isa VBinder || v isa VSort || v isa VVar || v isa VSmallNat || v isa VBigNat) && return v
    v isa Union{VApp,VProj} && v.normal === v && return v
    reduciblewhnf(e,v)
end
function reduciblewhnf(e::ExportEnv,v::Value)::Value
    Base.@nospecialize v
    start = v
    e.whnfdepth >= 768 && decline("conversion depth limit")
    e.whnfdepth += 1
    try
        e.whnfdepth > 32 && return deepwhnf(e,v)
        while true
            next = unfold(e,v,true)
            if isnothing(next)
                !e.speculative && start isa Union{VApp,VProj} && (start.normal = v)
                return v
            end
            v = next
        end
    finally
        e.whnfdepth -= 1
    end
end
# An open term such as Nat.sub x k can produce k nested eliminations.
# Evaluate their major premises on a heap stack instead of Julia's call stack.
struct EliminationFrame
    start::Value
    elim::Union{VApp,VProj}
    apply::Bool
end
struct ArithmeticFrame
    start::Value
    app::VApp
    op::Symbol
    left::Union{Nothing,UInt64,BigInt}
    successors::Int
end
function deepwhnf(e::ExportEnv,@nospecialize(v::Value))::Value
    frames = Union{EliminationFrame,ArithmeticFrame}[]
    start = v
    while true
        major = nothing
        apply = false
        if v isa VProj && isnothing(v.normal)
            major = v.source
        elseif v isa VApp && isnothing(v.normal)
            if v.head isa VProj
                # Expose the projected function before applying its arguments.
                # Normalizing a partially applied Nat.div here would unfold
                # its implementation before the numeral reducer sees both args.
                projection = v.head::VProj
                projected = projection.normal
                if !isnothing(projected) && projected !== projection
                    result = applyspine(e,projected,v)
                    v.normal = result
                    v = result
                    continue
                end
                major,apply = projection.source,true
            elseif v.head isa VConst
                vhead = v.head::VConst
                op = v.arity == 2 ? get(e.native,vhead.name,:none) : :none
                if op !== :none && numericarg(e,(v.fn::VApp).arg) && numericarg(e,v.arg)
                    e.fuel -= 1
                    e.fuel > 0 || decline("conversion step limit")
                    push!(frames,ArithmeticFrame(start,v,op,nothing,0))
                    start = v = (v.fn::VApp).arg
                    continue
                end
                r = get(e.recursors,vhead.name,nothing)
                if !isnothing(r)
                    n = r.nparams+r.nmotives+r.nminors+r.nindices+1
                    if v.arity == n
                        major = v.arg
                    elseif v.arity > n
                        major,apply = v.fn,true
                    end
                end
            end
        end
        if !isnothing(major)
            e.fuel -= 1
            e.fuel > 0 || decline("conversion step limit")
            push!(frames,EliminationFrame(start,v::Union{VApp,VProj},apply))
            start = v = major
            continue
        end
        next = unfold(e,v)
        if !isnothing(next)
            v = next
            continue
        end
        while true
            !e.speculative && start isa Union{VApp,VProj} && (start.normal = v)
            isempty(frames) && return v
            frame = pop!(frames)
            if frame isa ArithmeticFrame
                app = frame.app
                number = v isa VNat ? v.value :
                    v isa VConst && v.name == e.nat[2] ? UInt64(0) : nothing
                if !isnothing(number) && frame.successors != 0
                    number = natadd(number,UInt64(frame.successors))
                end
                if isnothing(number) && issucc(e,v)
                    push!(frames,ArithmeticFrame(frame.start,app,frame.op,frame.left,frame.successors+1))
                    start = v = v.arg
                    break
                elseif isnothing(number)
                    # A closed axiom can have type Nat without being a literal.
                    # Its defining equation remains available for reduction.
                    apphead = app.head::VConst
                    d = e.declarations[apphead.name]
                    f = evaluate(e,d.body,Scope(nothing,d.params,apphead.levels))
                    v = applyval(e,applyval(e,f,(app.fn::VApp).arg),app.arg)
                elseif isnothing(frame.left)
                    push!(frames,ArithmeticFrame(frame.start,app,frame.op,number,0))
                    start = v = app.arg
                    break
                else
                    v = computeop(e,frame.op,frame.left,number)
                end
                app.normal = v
                start = frame.start
                break
            end
            elim = frame.elim
            start = frame.start
            result = if frame.apply && elim isa VApp && elim.head isa VProj
                projection = elim.head::VProj
                head = headval(v)
                st = e.structures[projection.name]
                if head isa VConst && head.name == st.ctor
                    f = spinearg(v,st.nparams+1+projection.index)
                    projection.normal = f
                    applyspine(e,f,elim)
                end
            elseif frame.apply
                elimapp = elim::VApp
                elimapp.fn === v ? nothing : applyval(e,v,elimapp.arg)
            elseif elim isa VProj
                head = headval(v)
                st = e.structures[elim.name]
                head isa VConst && head.name == st.ctor ? spinearg(v,st.nparams+1+elim.index) : nothing
            else
                iotastep(e,elim::VApp,v)
            end
            if !isnothing(result)
                elim.normal = result
                v = result
                break
            end
            !e.speculative && (elim.normal = elim)
            v = elim
        end
    end
end
function evaluate(e::ExportEnv, id, s)::Value
    if e.facts[id].support == 0 && e.nodes[id].tag in (App,Pi,Lam,LetTerm,Proj,ConstTerm)
        key = (id,termsubstid(e,id,s))
        val = get(e.evaluations,key,nothing)
        isnothing(val) || return val
        val = evalnode(e,id,isnothing(s.ctx) ? s : rescope(s,nothing))
        e.evaluations[key] = val
        return val
    elseif (e.facts[id].support <= 63 && e.nodes[id].tag == Pi && ispow2(e.facts[id].mask)) ||
           (e.facts[id].uses == 2 && e.nodes[id].tag in (App,Lam,Pi,LetTerm,Proj))
        e.facts[id].support <= 63 && return capturedvalue(evalnode,e,id,s,e.openvalues)
        val = localcached(s,:evaluated,id)
        isnothing(val) || return val
        val = evalnode(e,id,s)
        localremember!(s,:evaluated,id,val)
        return val
    end
    evalnode(e,id,s)
end
# Share an open term across environments that agree on every variable it
# reads. Both the value and its type matter when inferring an open term.
@inline function agreecapture(a,b,bits)
    while a !== b
        a.val === b.val && a.ty === b.ty || return false
        bits >>= 1
        iszero(bits) && break
        d = trailing_zeros(bits)
        a = lookup(outerbinding(a),d)
        b = lookup(outerbinding(b),d)
        bits >>= d
    end
    true
end
openthunk(e::ExportEnv,id,s) = Delayed(e,id,s,nothing)
checkopen(e::ExportEnv,id,s) = infernode(e,id,s,true)
@inline function capturekey(e::ExportEnv,id,s,cache)
    bits = e.facts[id].mask
    d = trailing_zeros(bits)
    binding = lookup(s.ctx,d)
    bits >>= d
    sub = termsubstid(e,id,s)
    val = binding.val
    # The hash only selects a slot. Even constants with the same name can
    # have different universe arguments, so captureget checks the values.
    valuehash = if val isa Union{VVar,Delayed,VBinder,VApp,VProj}
        ((UInt(pointer_from_objref(val)) >> 4) * 0xbf58476d1ce4e5b9) >> 32
    elseif val isa VConst
        UInt(val.name) * 0x9e3779b97f4a7c15
    else
        bitrotate(objectid(val),21)
    end
    hash = UInt(id)*0x9e3779b97f4a7c15 ⊻ valuehash ⊻ UInt(sub)
    # Adjacent captured variables can differ independently at this expression.
    if !iszero(bits & 2)
        second = binding.link.val
        if second isa Union{VVar,Delayed}
            hash ⊻= ((UInt(pointer_from_objref(second)) >> 4) * 0x94d049bb133111eb) >> 32
        end
    end
    i = 1+Int(hash & UInt(length(cache.keys)-1))
    key = (UInt64(id) << 32) | UInt64(sub)
    i,key,binding,bits
end
@inline function captureget(cache,i,key,binding,bits)
    if (@inbounds cache.keys[i]) == key &&
       agreecapture((@inbounds cache.bindings[i])::Binding,binding,bits)
        return something(@inbounds cache.results[i])
    end
    nothing
end
@inline function captureput!(cache,i,key,binding,val)
    # Computing val may have occupied this slot in the meantime.
    iszero(@inbounds cache.keys[i]) && push!(cache.slots,i)
    @inbounds begin
        cache.keys[i] = key
        cache.bindings[i] = binding
        cache.results[i] = val
    end
    val
end
function capturedvalue(f,e,id,s,cache)::Value
    i,key,binding,bits = capturekey(e,id,s,cache)
    hit = captureget(cache,i,key,binding,bits)
    isnothing(hit) || return hit
    captureput!(cache,i,key,binding,f(e,id,s))
end
function evalnode(e::ExportEnv,id,s)::Value
    n = e.nodes[id]
    n.tag == Bound && return force(lookup(s.ctx,n.a).val)
    n.tag == SortTerm && return VSort(instantiate(e.universes,n.a,s))
    n.tag == ConstTerm && return constant(e,n,s)
    n.tag == StrLit && return VString(e.literals[n.a])
    if n.tag == NatLit
        first(e.nat) != 0 || decline("natural literal without validated Nat")
        number = get!(e.numbers,n.a) do
            str = e.literals[n.a]
            !isempty(str) && all(c->'0' <= c <= '9',str) || reject("invalid natural literal")
            small = ncodeunits(str) <= 20 ? tryparse(UInt64,str) : nothing
            isnothing(small) ? parse(BigInt,str) : small
        end
        return VNat(number)
    end
    if n.tag == App
        f = evaluate(e,n.a,s)
        x = n.c > 0 ? lookup(s.ctx,n.c-1).val : delay(e,n.b,s)
        return applyval(e,f,x)
    end
    n.tag == Proj && return VProj(n.a,n.b,delay(e,n.c,s))
    if n.tag == Pi || n.tag == Lam
        dom = n.tag == Lam ? delay(e,n.a,s,true) : evaluate(e,n.a,s)
        return VBinder(n.tag == Pi,dom,Closure(n.b,s,false))
    elseif n.tag == LetTerm
        ctx = bind(s.ctx,delay(e,n.b,s),evaluate(e,n.a,s))
        return evaluate(e,n.c,rescope(s,ctx))
    elseif n.tag == Annot
        return evaluate(e,n.a,s)
    end
    decline("evaluation of $(n.tag)")
end
function sortof(e::ExportEnv, id, s, checking=true)::Int32
    v = whnf(e,infer(e,id,s,checking))
    v isa VSort || reject("expected a type")
    v.level
end
function infer(e::ExportEnv, id, s, checking=true)::Value
    if e.facts[id].support == 0
        key = (id,termsubstid(e,id,s))
        val = get(e.checkedtypes,key,nothing)
        isnothing(val) || return val
        val = infernode(e,id,isnothing(s.ctx) ? s : rescope(s,nothing),checking)
        checking && (e.checkedtypes[key] = val)
        return val
    elseif e.facts[id].uses == 2 && e.nodes[id].tag in (App,Lam,Pi,LetTerm,Proj)
        checking && e.facts[id].support <= 63 && return capturedvalue(checkopen,e,id,s,e.opentypes)
        val = localcached(s,:checked,id)
        isnothing(val) || return val
        val = infernode(e,id,s,checking)
        checking && localremember!(s,:checked,id,val)
        return val
    end
    infernode(e,id,s,checking)
end
function infernode(e::ExportEnv,id,s,checking)::Value
    n = e.nodes[id]
    n.tag == Bound && return lookup(s.ctx,n.a).ty
    n.tag == SortTerm && return VSort(universe!(e.universes,LSucc,instantiate(e.universes,n.a,s)))
    if n.tag == NatLit
        evaluate(e,id,s)
        return VConst(first(e.nat),NOLEVELS)
    elseif n.tag == StrLit
        stringops!(e)
        return VConst(first(e.stringops),NOLEVELS)
    end
    if n.tag == ConstTerm
        c = constant(e,n,s)
        d = e.declarations[c.name]
        return evaluate(e,d.ty,Scope(nothing,d.params,c.levels))
    elseif n.tag == Pi || n.tag == Lam
        u = (checking || n.tag == Pi) ? sortof(e,n.a,s,checking) : ZERO
        dom = evaluate(e,n.a,s)
        ctx = freshbinding(e,s.ctx,dom)
        inner = rescope(s,ctx)
        if n.tag == Pi
            return VSort(universe!(e.universes,LIMax,u,sortof(e,n.b,inner,checking)))
        end
        checking && infer(e,n.b,inner)
        return VBinder(true,dom,Closure(n.b,s,true))
    elseif n.tag == App
        e.facts[id].appdepth >= 192 && return inferapps(e,id,s,checking)
        fn = whnf(e,infer(e,n.a,s,checking))
        fn isa VBinder || reject("application of a non-function")
        fn.pi || reject("application of a non-function")
        if n.c > 0
            binding = lookup(s.ctx,n.c-1)
            if checking
                compareval(e,binding.ty,fn.dom,depth(s.ctx)) ||
                    reject("type mismatch at expression $(n.b-1)")
            end
            return enter(e,fn,binding.val)
        end
        checking && checkterm(e,n.b,s,fn.dom)
        return enter(e,fn,delay(e,n.b,s))
    elseif n.tag == LetTerm
        checking && sortof(e,n.a,s)
        ty = evaluate(e,n.a,s)
        checking && checkterm(e,n.b,s,ty)
        ctx = bind(s.ctx,delay(e,n.b,s),ty)
        return infer(e,n.c,rescope(s,ctx),checking)
    elseif n.tag == Annot
        return infer(e,n.a,s,checking)
    elseif n.tag == Proj
        ty = infer(e,n.c,s,checking)
        return projectiontype(e,n.a,n.b,evaluate(e,n.c,s),ty)
    end
    decline("inference of $(n.tag)")
end
# Applications in the same lexical scope form a DAG ordered by internal
# expression ID. Compute deep chains from their leaves without growing the
# native call stack. Lambdas retain their ordinary bidirectional check.
function inferapps(e::ExportEnv,root,s,checking)::Value
    types = Dict{Int32,Union{Nothing,ValueEntry}}()
    todo = Int32[root]
    order = Int32[]
    while !isempty(todo)
        id = pop!(todo)
        haskey(types,id) && continue
        known = e.facts[id].support == 0 ? get(e.checkedtypes,(id,termsubstid(e,id,s)),nothing) : localcached(s,:checked,id)
        types[id] = isnothing(known) ? nothing : ValueEntry(known)
        isnothing(known) || continue
        push!(order,id)
        n = e.nodes[id]
        e.nodes[n.a].tag == App && push!(todo,n.a)
        checking && e.nodes[n.b].tag == App && push!(todo,n.b)
    end
    sort!(order)
    for id in order
        n = e.nodes[id]
        ty = e.nodes[n.a].tag == App ? (types[n.a]::ValueEntry).value : infer(e,n.a,s,checking)
        fn = whnf(e,ty)
        fn isa VBinder || reject("application of a non-function")
        fn.pi || reject("application of a non-function")
        if checking
            if e.nodes[n.b].tag == App
                compareval(e,(types[n.b]::ValueEntry).value,fn.dom,depth(s.ctx)) ||
                    reject("type mismatch at expression $(n.b-1)")
            else
                checkterm(e,n.b,s,fn.dom)
            end
        end
        result = enter(e,fn,delay(e,n.b,s))
        types[id] = ValueEntry(result)
        if checking && e.facts[id].uses == 2
            if e.facts[id].support == 0
                e.checkedtypes[(id,termsubstid(e,id,s))] = result
            else
                localremember!(s,:checked,id,result)
            end
        end
    end
    (types[root]::ValueEntry).value
end

function sameclosure(e::ExportEnv,id,a,b,skip,budget)
    samelevels(e,id,a,b) || return false
    a.ctx === b.ctx && return true
    ca,cb = a.ctx,b.ctx
    for i in 1:e.facts[id].support-skip
        isnothing(ca) && return false
        isnothing(cb) && return false
        if e.facts[id].support > 63 || !iszero((e.facts[id].mask >> (i-1+skip)) & 1)
            fastsame(e,ca.val,cb.val,budget-1) || return false
        end
        ca,cb = outerbinding(ca),outerbinding(cb)
    end
    true
end

function captureseq(e::ExportEnv,a,b,k)
    if a.infertype || b.infertype || a.body != b.body ||
       !samelevels(e,a.body,a.scope,b.scope)
        return false
    end
    speculate(equalcaptures,e,a.body,a.scope.ctx,b.scope.ctx,k,1)
end

parametersfirst(e) = e.parametersfirst || (e.speculative ? e.probeparametersfirst : e.fuel < e.switchfuel)

@inline function speculate(f::F,e::ExportEnv,args...) where F
    e.speculative && return f(e,args...)
    runprobe(f,e,e.probelimit,args...)
end

@inline function runprobe(f::F,e::ExportEnv,limit,args...) where F
    before = e.fuel
    depth = e.convdepth
    allowance = min(limit,before)
    beta = e.betas
    trialbeta = min(2allowance,beta)
    # Keep the surrounding argument order while the probe uses its own fuel.
    e.probeparametersfirst = parametersfirst(e)
    e.betas = trialbeta
    e.fuel = allowance
    e.speculative = true
    try
        f(e,args...)
    catch ex
        ex isa Verdict && ex.code == 2 &&
            ex.message in ("conversion step limit","conversion depth limit","beta reduction limit",
                           "numeral allocation limit") || rethrow()
        false
    finally
        e.convdepth = depth
        e.speculative = false
        e.probeparametersfirst = false
        e.fuel = before - (allowance - e.fuel)
        e.betas = beta - (trialbeta - e.betas)
    end
end
function equalcaptures(e::ExportEnv,id,ca,cb,k,skip)
    for i in 1:e.facts[id].support-skip
        isnothing(ca) && return false
        isnothing(cb) && return false
        if e.facts[id].support > 63 || !iszero((e.facts[id].mask >> (i-1+skip)) & 1)
            compareval(e,ca.val,cb.val,k) || return false
        end
        ca,cb = outerbinding(ca),outerbinding(cb)
    end
    true
end

# Prefer reducing the recursor with a visible constructor or closed major
# premise. A recursor on open arithmetic can otherwise enumerate thousands
# of predecessors before exposing the neutral variable.
function recmajor(e::ExportEnv,@nospecialize(v::Value))
    v isa VApp || return nothing
    head = v.head
    head isa VConst || return nothing
    r = get(e.recursors,head.name,nothing)
    isnothing(r) && return nothing
    n = r.nparams+r.nmotives+r.nminors+r.nindices+1
    v.arity >= n || return nothing
    spinearg(v,n)
end

function preferother(e::ExportEnv,a::Value,b::Value)
    Base.@nospecialize a b
    major = recmajor(e,a)
    isnothing(major) && return false
    major = force(major)
    rec = e.recursors[((a::VApp).head::VConst).name]
    head = headval(major)
    (major isa VNat || head isa VConst && haskey(rec.rules,head.name)) && return false
    closedarg(e,major,12) && return false
    b isa Union{VApp,VProj,VConst} || return false
    deltaheight(e,b) >= 0 && return true
    other = recmajor(e,b)
    isnothing(other) && return false
    other = force(other)
    head = headval(other)
    other isa VNat || head isa VConst && haskey(e.recursors[((b::VApp).head::VConst).name].rules,head.name) ||
        closedarg(e,other,12)
end

function deltaheight(e::ExportEnv,@nospecialize(v::Value))::Int
    head = headval(v)
    head isa VConst || return -1
    d = e.declarations[head.name]
    d.body == 0 ? -1 : d.height
end
function nativevalue(e::ExportEnv,@nospecialize(v::Value))::Union{Nothing,Value}
    v isa VApp || return nothing
    v.arity == 2 || return nothing
    head = v.head
    head isa VConst || return nothing
    op = get(e.native,head.name,:none)
    op === :none && return nothing
    normal = v.normal
    normal isa VNat && return normal
    val = nativeop(e,op,(v.fn::VApp).arg,v.arg)
    if isnothing(val) && op in (:ble,:beq) && !e.speculative
        probe = speculate(canceloffset,e,v)
        probe isa Value && (val = probe)
    end
    isnothing(val) || (v.normal = val)
    val
end
function delta(e::ExportEnv,@nospecialize(v::Value))::Value
    normal = v isa VApp ? v.normal : nothing
    if !isnothing(normal) && normal !== v
        return normal
    end
    val = nativevalue(e,v)
    isnothing(val) || return val
    h = headval(v)
    result = unfoldbody(e,v,h,e.declarations[h.name])
    v isa VApp && (v.normal = result)
    result
end

# Saturated definitions commonly have several parameters. Enter the body once
# and apply the existing argument spine in order without allocating a vector.
function applyshortspine(e::ExportEnv,f::Value,v::VApp)::Value
    Base.@nospecialize f
    prefix = v.fn
    part = prefix isa VApp ? applyshortspine(e,f,prefix) : f
    applyval(e,part,v.arg)
end

function applyspine(e::ExportEnv,@nospecialize(f::Value),v::VApp)::Value
    v.arity <= 32 && return applyshortspine(e,f,v)
    _,args = spine(v)
    applied(e,f,args)
end
function projectionbody(e::ExportEnv,id)
    id == 0 && return nothing
    n = e.nodes[id]
    count = Int32(0)
    while n.tag == Lam
        count += Int32(1)
        n = e.nodes[n.b]
    end
    n.tag == Proj || return nothing
    source = e.nodes[n.c]
    source.tag == Bound && source.a < count || return nothing
    FieldProjection(count,count-source.a,n.a,n.b)
end
function applysuffix(e::ExportEnv,f::Value,v::VApp,count)::Value
    Base.@nospecialize f
    v.arity == count && return f
    applyval(e,applysuffix(e,f,v.fn::VApp,count),v.arg)
end
# Recognize checked wrappers whose recursor minors are the corresponding
# outer branch applied to the constructor fields, ignoring every IH.
function exprspine(e::ExportEnv,id)
    args = Int32[]
    n = e.nodes[id]
    while n.tag == App
        push!(args,n.b)
        n = e.nodes[n.a]
    end
    n,reverse!(args)
end
# After stripping the minor's lambdas, its outer parameters come first,
# followed by constructor fields. Negative operands denote closed syntax
# instantiated with the wrapper's own universe arguments.
function matchoperand(e::ExportEnv,id,count,bound)
    n = e.nodes[id]
    n.tag == Bound && n.a < count+bound && return Int32(count+bound-n.a)
    e.facts[id].support == 0 ? -id : Int32(0)
end
function forwardbranch(e::ExportEnv,id,count,b,extra)
    n = e.nodes[id]
    bound = 0
    while n.tag == Lam && bound < b.fields
        bound += 1
        id = n.b
        n = e.nodes[id]
    end
    ops = Int32[]
    while n.tag == App
        x = matchoperand(e,n.b,count,bound)
        x == 0 && return nothing
        push!(ops,x)
        id = n.a
        n = e.nodes[id]
    end
    x = matchoperand(e,id,count,bound)
    x == 0 && return nothing
    push!(ops,x)
    reverse!(ops)
    for i in bound+1:b.fields
        push!(ops,Int32(count+i))
    end
    for id in extra
        x = matchoperand(e,id,count,0)
        x == 0 && return nothing
        push!(ops,x)
    end
    if 1 <= ops[1] <= count && length(ops) == 1+b.fields &&
       all(ops[i+1] == count+i for i in 1:b.fields)
        return CaseBranch(ops[1],b.parameters,b.fields)
    end
    CaseBranch(0,b.parameters,b.fields,ops)
end
function forwardcases(e::ExportEnv,head,args,count)
    d = get(e.declarations,head.a,nothing)
    isnothing(d) && return nothing
    c = d.cases
    isnothing(c) && return nothing
    c.count <= length(args) || return nothing
    major = e.nodes[args[c.major]]
    projection = c.projection
    if major.tag == App && isnothing(projection)
        projhead,pargs = exprspine(e,args[c.major])
        projhead.tag == ConstTerm || return nothing
        pd = get(e.declarations,projhead.a,nothing)
        isnothing(pd) && return nothing
        projection = pd.projection
        isnothing(projection) && return nothing
        length(pargs) == projection.count || return nothing
        major = e.nodes[pargs[projection.argument]]
    end
    major.tag == Bound && major.a < count || return nothing
    branches = Dict{Int32,CaseBranch}()
    for (ctor,b) in c.branches
        isnothing(b.call) || continue
        branch = isnothing(b.operands) ? forwardbranch(e,args[b.argument],count,b,@view args[c.count+1:end]) : nothing
        if isnothing(branch)
            call = BranchCall(head,args,c.count,b.argument,b.operands)
            branch = CaseBranch(0,b.parameters,b.fields,nothing,call)
        end
        branches[ctor] = branch
    end
    isempty(branches) ? nothing : CaseAnalysis(count,count-major.a,branches,projection)
end
function casesbody(e::ExportEnv,id)
    id == 0 && return nothing
    count = 0
    n = e.nodes[id]
    while n.tag == Lam
        count += 1
        id = n.b
        n = e.nodes[id]
    end
    n.tag == App && count > 0 || return nothing
    head,args = exprspine(e,id)
    head.tag == ConstTerm || return nothing
    r = get(e.recursors,head.a,nothing)
    isnothing(r) && return forwardcases(e,head,args,count)
    r.nindices == 0 && r.nmotives == 1 && !isempty(r.rules) &&
        length(args) == r.nparams+1+r.nminors+1 || return nothing
    major = e.nodes[last(args)]
    major.tag == Bound && major.a < count || return nothing
    branches = Dict{Int32,CaseBranch}()
    for (cid,rule) in r.rules
        isnothing(rule.recursivefields) && return nothing
        id = args[rule.minor]
        bound = 0
        while e.nodes[id].tag == Lam
            bound += 1
            id = e.nodes[id].b
        end
        branch,fields = exprspine(e,id)
        branch.tag == Bound && 0 <= branch.a-bound < count || return nothing
        length(fields) == rule.nfields && bound == rule.nfields+length(rule.recursivefields) || return nothing
        for (i,field) in enumerate(fields)
            n = e.nodes[field]
            n.tag == Bound && n.a == bound-i || return nothing
        end
        branches[cid] = CaseBranch(count+bound-branch.a,rule.ctorparams,rule.nfields)
    end
    CaseAnalysis(count,count-major.a,branches)
end
casefield(@nospecialize(major::Value),b::CaseBranch,i)::Value =
    major isa VNat ? VNat(major.value-UInt64(1)) : spinearg(major,b.parameters+i)
function casevalue(e::ExportEnv,v::VApp,c::CaseAnalysis,strict::Bool=false)::Union{Nothing,Value}
    major = force(spinearg(v,c.major))
    if !isnothing(c.projection)
        p = c.projection
        st = e.structures[p.family]
        h = headval(major)
        if !(h isa VConst && h.name == st.ctor)
            strict && e.whnfdepth < 32 || return nothing
            major = whnf(e,major)
            h = headval(major)
        end
        h isa VConst || return nothing
        h.name == st.ctor || return nothing
        major = force(spinearg(major,st.nparams+p.field+1))
    end
    for _ in 1:8
        major isa Union{VApp,VProj} || break
        next = major.normal
        isnothing(next) && break
        next === major && break
        major = force(next)
    end
    if strict && e.whnfdepth < 32 && !(major isa VNat)
        h = headval(major)
        if !(h isa VConst && haskey(c.branches,h.name))
            major = whnf(e,major)
        end
    end
    if major isa VNat
        zero = iszero(major.value)
        cid = zero ? e.nat[2] : e.nat[3]
        arity = zero ? 0 : 1
    else
        head = headval(major)
        head isa VConst || return nothing
        cid = head.name
        arity = major isa VApp ? major.arity : 0
    end
    b = get(c.branches,cid,nothing)
    isnothing(b) && return nothing
    arity == b.parameters+b.fields || return nothing
    if !isnothing(b.call)
        val = branchcall(e,v,c.count,major,b,b.call)
    elseif isnothing(b.operands)
        val = spinearg(v,b.argument)
        for i in 1:b.fields
            val = applyval(e,val,casefield(major,b,i))
        end
    else
        h = v.head::VConst
        scope = Scope(nothing,e.declarations[h.name].params,h.levels)
        ops = b.operands
        val = caseoperand(e,v,c.count,major,b,scope,first(ops),true)
        for x in Iterators.drop(ops,1)
            val = applyval(e,val,caseoperand(e,v,c.count,major,b,scope,x,false))
        end
    end
    applysuffix(e,val,v,c.count)
end
# A negative operand is a closed expression of the matcher definition; the
# others select a matcher argument or a field of the major premise.
function caseoperand(e::ExportEnv,v::VApp,count,@nospecialize(major::Value),b::CaseBranch,scope,x,head::Bool)::Value
    x < 0 && return head ? evaluate(e,-x,scope) : delay(e,-x,scope)
    arg = x <= count ? spinearg(v,x) : casefield(major,b,x-count)
    head ? force(arg) : arg
end
# Replay the checked inner branch in its caller's lexical scope. Closed
# operands from the inner definition use its own universe substitution.
function branchcall(e::ExportEnv,v::VApp,count,@nospecialize(major::Value),b::CaseBranch,call::BranchCall)::Value
    h = v.head
    d = e.declarations[h.name]
    scope = Scope(nothing,d.params,h.levels)
    body = d.body
    for i in 1:count
        n = e.nodes[body]
        scope = rescope(scope,bind(scope.ctx,spinearg(v,i),delay(e,n.a,scope,true)))
        body = n.b
    end
    ops = call.operands
    if isnothing(ops)
        val = evaluate(e,call.args[call.argument],scope)
        for i in 1:b.fields
            val = applyval(e,val,casefield(major,b,i))
        end
    else
        inner = constant(e,call.head,scope)
        closed = Scope(nothing,e.declarations[inner.name].params,inner.levels)
        val = force(calloperand(e,call,major,b,scope,closed,first(ops)))
        for x in Iterators.drop(ops,1)
            val = applyval(e,val,calloperand(e,call,major,b,scope,closed,x))
        end
    end
    for i in call.arity+1:length(call.args)
        val = applyval(e,val,delay(e,call.args[i],scope))
    end
    val
end
# Operands of a replayed inner branch, suspended in their own scopes.
function calloperand(e::ExportEnv,call::BranchCall,@nospecialize(major::Value),b::CaseBranch,scope,closed,x)::Value
    x < 0 && return delay(e,-x,closed)
    x <= call.arity && return delay(e,call.args[x],scope)
    casefield(major,b,x-call.arity)
end
function unfoldbody(e::ExportEnv,@nospecialize(v::Value),h::VConst,d::Declaration,strict::Bool=false)::Value
    if v isa VApp
        rule = get(e.listrules,h.name,nothing)
        if rule isa ListRule && rule.arity == v.arity
            val = liststep(e,rule,v,h,strict)
            isnothing(val) || return val
        elseif rule isa IndexRule && v.arity == 4
            val = listindex(e,rule,v,h,strict)
            isnothing(val) || return val
        elseif rule isa ZipRule && v.arity == 6
            val = zipstep(e,rule,v,h,strict)
            isnothing(val) || return val
        end
        op = get(e.intnative,h.name,:none)
        if op !== :none
            val = signedop(e,v,op)
            isnothing(val) || return val
        end
    end
    c = d.cases
    if !isnothing(c) && v isa VApp && c.count <= v.arity <= 32
        val = casevalue(e,v,c,strict)
        isnothing(val) || return val
    end
    proj = d.projection
    if !isnothing(proj) && v isa VApp && proj.count <= v.arity <= 32
        src = spinearg(v,proj.argument)
        field = VProj(proj.family,proj.field,src)
        return applysuffix(e,field,v,proj.count)
    end
    f = evaluate(e,d.body,Scope(nothing,d.params,h.levels))
    v isa VApp || return f
    applyspine(e,f,v)
end

function projectioneq(e::ExportEnv,a::VProj,b::VProj,k::Int)::Bool
    an,bn = a.normal,b.normal
    if !isnothing(an) && an !== a && !isnothing(bn) && bn !== b
        return compareval(e,an,bn,k)
    end
    left,right = force(a.source),force(b.source)
    st = e.structures[a.name]
    while true
        fastsame(e,left,right,6) && return true
        lh,rh = deltaheight(e,left),deltaheight(e,right)
        if lh == rh == -1
            lv,rv = force(left),force(right)
            l,r = headval(lv),headval(rv)
            arity = st.nparams + st.nfields
            lc = l isa VConst && l.name == st.ctor && (lv isa VApp ? lv.arity : 0) == arity
            rc = r isa VConst && r.name == st.ctor && (rv isa VApp ? rv.arity : 0) == arity
            if lc
                left = spinearg(lv,st.nparams+a.index+1)
                a.normal = left
                if rc
                    right = spinearg(rv,st.nparams+b.index+1)
                    b.normal = right
                    return compareval(e,left,right,k)
                end
                return compareval(e,left,b,k)
            elseif rc
                right = spinearg(rv,st.nparams+b.index+1)
                b.normal = right
                return compareval(e,a,right,k)
            end
            # The caller can still compare the original projection sources.
            # Avoid opening a second, unconstrained comparison here.
            return false
        end
        lh >= rh && (left = delta(e,left))
        rh >= lh && (right = delta(e,right))
    end
end

function projectedapps(e::ExportEnv,a::VApp,b::VApp,k::Int)::Bool
    projectioneq(e,a.head,b.head,k) && sameargs(e,a,b,k)
end

function samehead(e::ExportEnv,a::Value,b::Value)
    Base.@nospecialize a b
    a === b || (a isa VConst && b isa VConst && a.name == b.name &&
        length(a.levels) == length(b.levels) &&
        all(ueq(e.universes,u,v) for (u,v) in zip(a.levels,b.levels)))
end

function fastsame(e::ExportEnv,a::Value,b::Value,budget::Int)::Bool
    Base.@nospecialize a b
    a === b && return true
    budget <= 0 && return false
    if a isa Delayed && b isa Delayed
        return a.expr == b.expr && sameclosure(e,a.expr,a.scope,b.scope,0,budget)
    elseif a isa VBinder && b isa VBinder && a.pi == b.pi
        ca,cb = a.closure,b.closure
        return !ca.infertype && !cb.infertype && ca.body == cb.body &&
               sameclosure(e,ca.body,ca.scope,cb.scope,1,budget) && fastsame(e,a.dom,b.dom,budget-1)
    elseif a isa VConst && b isa VConst
        return a.name == b.name && a.levels == b.levels
    elseif a isa VApp && b isa VApp && a.arity == b.arity
        return fastsame(e,a.fn,b.fn,budget-1) && fastsame(e,a.arg,b.arg,budget-1)
    elseif a isa VProj && b isa VProj
        return a.name == b.name && a.index == b.index && fastsame(e,a.source,b.source,budget-1)
    end
    false
end

# Check parameters first. Later arguments can depend on these parameters.
# Both spines have the same arity, so a non-application ends both.
function sameargs(e::ExportEnv,@nospecialize(a::Value),@nospecialize(b::Value),k::Int,mask::UInt64=UInt64(0))::Bool
    a === b || !(a isa VApp) || sameappargs(e,a,b::VApp,k,mask)
end
function sameappargs(e::ExportEnv,a::VApp,b::VApp,k::Int,mask::UInt64)::Bool
    a === b && return true
    left = a.fn
    left isa VApp && !sameappargs(e,left,b.fn::VApp,k,mask) && return false
    # The earlier arguments now determine the same proposition on both sides.
    !iszero((mask >> (a.arity-1)) & 1) || compareval(e,a.arg,b.arg,k)
end

# Repeated optional probes can revisit the same reducible head without
# establishing congruence. Let the ordinary reduction paths decide equality.
function probecongruence(e::ExportEnv,a::VApp,b::VApp,k::Int,mask::UInt64)::Bool
    misses = e.congruencemisses
    order = parametersfirst(e)
    available = min(e.fuel,e.betas,e.speculative ? typemax(Int) : e.probelimit)
    slot = 1+Int((applicationhash(a) ⊻ bitrotate(applicationhash(b),17) ⊻ mask) & UInt(length(misses)-1))
    prior = @inbounds misses[slot]
    if !isnothing(prior) && prior.epoch == e.probeepoch &&
       prior.a === a && prior.b === b && prior.depth == k && prior.mask == mask &&
       prior.parametersfirst == order && prior.available >= available
        return false
    end
    (e.speculative ? sameargs(e,a,b,k,mask) : speculate(sameargs,e,a,b,k,mask)) && return true
    @inbounds misses[slot] = CongruenceMiss(a,b,k,e.probeepoch,mask,order,available)
    return false
end

const EquivValue = Union{Delayed,VApp,VBinder,VProj}

function compareval(e::ExportEnv, a::Value, b::Value, k::Int; proofs::Bool=true)::Bool
    Base.@nospecialize a b
    a === b && return true
    a isa EquivValue || return comparecounted(e,a,b,k,proofs)
    b isa EquivValue || return comparecounted(e,a,b,k,proofs)
    equivroot(a) === equivroot(b) && return true
    # A miss can only cut short another optional probe. Full conversion
    # still decides every required check, and retries start a new epoch.
    slot = e.speculative ? probemissslot(e,a,b) : 0
    slot != 0 && probemissed(e,slot,a,b,k,proofs) && return false
    ok = comparecounted(e,a,b,k,proofs)
    ok && recordequal!(e,a,b,slot,k,proofs)
    ok
end

# Track the conversion depth around one comparison. Only the outermost
# comparison installs an exception handler: it may retry, and it restores
# the depth after a failure. Handlers that resume inside a conversion, such
# as speculative probes, restore the depth they started from.
function comparecounted(e::ExportEnv,a::Value,b::Value,k::Int,proofs::Bool)::Bool
    Base.@nospecialize a b
    e.convdepth == 0 && return guardedcompare(e,a,b,k,proofs)
    e.convdepth += 1
    ok = comparecore(e,a,b,k,proofs)
    e.convdepth -= 1
    ok
end

function guardedcompare(e::ExportEnv,a::Value,b::Value,k::Int,proofs::Bool)::Bool
    Base.@nospecialize a b
    e.convdepth = 1
    try
        comparecore(e,a,b,k,proofs)
    catch err
        e.convdepth = 1
        !e.speculative && e.retryconversion && err isa Verdict && err.code == 2 &&
            err.message in ("conversion step limit","conversion depth limit","beta reduction limit") || rethrow()
        retryconversion(e,a,b,k,proofs) || rethrow()
        true
    finally
        e.convdepth = 0
    end
end

function probemissslot(e::ExportEnv,a::EquivValue,b::EquivValue)::Int
    Base.@nospecialize a b
    1+Int((applicationhash(a) ⊻ bitrotate(applicationhash(b),17)) & UInt(length(e.probemisses)-1))
end

# Report a recorded miss for the same optional search, or record this one.
# Recursive re-entry and an attempt interrupted by a resource limit both
# leave permission to stop the same optional search early.
function probemissed(e::ExportEnv,slot::Int,a::EquivValue,b::EquivValue,k::Int,proofs::Bool)::Bool
    Base.@nospecialize a b
    hit = @inbounds e.probemisses[slot]
    available = min(e.fuel,e.betas)
    order = e.probeparametersfirst
    if !isnothing(hit) && hit.epoch == e.probeepoch && hit.a === a && hit.b === b &&
       hit.depth == k && hit.proofs == proofs && hit.parametersfirst == order && hit.available >= available
        return true
    end
    @inbounds e.probemisses[slot] = ProbeMiss(a,b,k,e.probeepoch,available,proofs,order)
    false
end

function recordequal!(e::ExportEnv,a::EquivValue,b::EquivValue,slot::Int,k::Int,proofs::Bool)
    Base.@nospecialize a b
    ra,rb = equivroot(a),equivroot(b)
    if ra !== rb
        setequivalent!(ra,rb)
        push!(e.equalvalues,ra)
    end
    slot == 0 && return
    hit = @inbounds e.probemisses[slot]
    if !isnothing(hit) && hit.a === a && hit.b === b && hit.depth == k && hit.proofs == proofs
        @inbounds e.probemisses[slot] = nothing
    end
    nothing
end

# Revisit the exhausted pair once while its evaluated values are still available.
# Each strategy uses a fresh epoch for optional probe misses.
function retryconversion(e::ExportEnv,a::Value,b::Value,k::Int,proofs::Bool)::Bool
    Base.@nospecialize a b
    e.retryconversion = false
    oldlimit,oldswitch,olddepth = e.probelimit,e.switchfuel,e.convlimit
    oldorder,oldforward = e.parametersfirst,e.forwardcongruence
    allowance = 5_000_000
    try
        # Try wide congruence briefly, then compare from the final argument.
        # The last trial uses short probes before unfolding definitions.
        for (limit,order,forward,steps) in ((max(oldlimit,16384),true,false,192_000),
                                          (oldlimit,false,false,750_000),
                                          (min(oldlimit,64),false,true,2_000_000))
            e.probeepoch += 1
            e.probelimit = limit
            e.parametersfirst = order
            e.forwardcongruence = forward
            # Keep the first trial within the original recursion bound.
            e.convlimit = forward ? max(olddepth,4096) : olddepth
            e.switchfuel = 0
            e.fuel = e.betas = steps
            try
                if comparecore(e,a,b,k,proofs)
                    # Give the remaining declaration the unused retry budget.
                    e.fuel += allowance-steps
                    e.betas += allowance-steps
                    return true
                end
            catch ex
                e.convdepth = 1
                ex isa Verdict && ex.code in (1,2) || rethrow()
            end
        end
        false
    finally
        e.probelimit,e.switchfuel,e.convlimit = oldlimit,oldswitch,olddepth
        e.parametersfirst,e.forwardcongruence = oldorder,oldforward
    end
end

# Branch on the concrete representation so field access stays static.
function equivalentof(v::EquivValue)::Union{Nothing,Value}
    Base.@nospecialize v
    v isa VApp && return v.equivalent
    v isa Delayed && return v.equivalent
    v isa VProj && return v.equivalent
    (v::VBinder).equivalent
end

function setequivalent!(v::EquivValue,@nospecialize(root::Union{Nothing,Value}))
    if v isa VApp
        v.equivalent = root
    elseif v isa Delayed
        v.equivalent = root
    elseif v isa VProj
        v.equivalent = root
    else
        (v::VBinder).equivalent = root
    end
    nothing
end

function equivroot(v::EquivValue)::EquivValue
    Base.@nospecialize v
    p = equivalentof(v)
    isnothing(p) && return v
    root = p::EquivValue
    while true
        next = equivalentof(root)
        isnothing(next) && break
        root = next::EquivValue
    end
    p === root || setequivalent!(v,root)
    root
end

function clearequivalences!(e::ExportEnv)
    for value in e.equalvalues
        setequivalent!(value::EquivValue,nothing)
    end
    empty!(e.equalvalues)
end
@noinline # Stay at a closed definition while its counterpart selects a branch.
# Stopping at a shared constant avoids normalizing its potentially large body.
function meetconstant(e::ExportEnv,c::VConst,@nospecialize(v::Value))::Bool
    for _ in 1:24
        v = force(v)
        v isa VConst && return samehead(e,c,v)
        v isa Union{VApp,VProj} || return false
        v = unfold(e,v)
        isnothing(v) && return false
    end
    false
end
# Only inspect saturated constructors known to inhabit Type at every universe
# substitution. A mismatch in a data field rules out constructor equality.
function constructorclash(e::ExportEnv,@nospecialize(a::Value),@nospecialize(b::Value),budget::Int)::Bool
    a === b && return false
    a isa VNat && b isa VNat && return a.value != b.value
    ah,bh = headval(a),headval(b)
    ah isa VConst || return false
    bh isa VConst || return false
    left = get(e.datactors,ah.name,nothing)
    isnothing(left) && return false
    (a isa VApp ? a.arity : 0) == left[2] || return false
    if ah.name != bh.name
        right = get(e.datactors,bh.name,nothing)
        return !isnothing(right) && (b isa VApp ? b.arity : 0) == right[2]
    end
    (b isa VApp ? b.arity : 0) == left[2] && budget > 0 || return false
    while a isa VApp && b isa VApp && a.arity > left[1]
        constructorclash(e,a.arg,b.arg,budget-1) && return true
        a,b = a.fn,b.fn
    end
    false
end
# Congruence on suspended applications can avoid allocating their neutral
# spines. Each expression keeps its own environment and universe substitution.
# A bound operand may already hold a neutral value. Compare its spine with
# the other expression in place, resolving bound variables in their own scope.
# A failed or depth-limited probe falls through to ordinary value conversion.
function sameoperand(e::ExportEnv,v::Value,id,s,budget)::Bool
    Base.@nospecialize v
    if v isa Delayed
        return sameopenexpr(e,v.expr,v.scope,id,s,budget)
    end
    n = e.nodes[id]
    if n.tag == Bound
        return fastsame(e,v,lookup(s.ctx,n.a).val,budget)
    elseif budget > 0 && v isa VApp && n.tag == App
        return sameoperand(e,v.fn,n.a,s,budget-1) && sameoperand(e,v.arg,n.b,s,budget-1)
    elseif v isa VConst && n.tag == ConstTerm && v.name == n.a
        return v.levels == constant(e,n,s).levels
    elseif v isa VSort && n.tag == SortTerm
        return v.level == instantiate(e.universes,n.a,s)
    end
    false
end
function sameopenexpr(e::ExportEnv,i,si,j,sj,budget)::Bool
    if i == j && sameclosure(e,i,si,sj,0,budget)
        return true
    end
    budget == 0 && return false
    a,b = e.nodes[i],e.nodes[j]
    if a.tag == Bound && b.tag == Bound
        return fastsame(e,lookup(si.ctx,a.a).val,lookup(sj.ctx,b.a).val,budget-1)
    elseif a.tag == Bound
        av = lookup(si.ctx,a.a).val
        return sameoperand(e,av,j,sj,budget-1)
    elseif b.tag == Bound
        bv = lookup(sj.ctx,b.a).val
        return sameoperand(e,bv,i,si,budget-1)
    elseif a.tag == ConstTerm && b.tag == ConstTerm && a.a == b.a
        return constant(e,a,si).levels == constant(e,b,sj).levels
    elseif a.tag == App && b.tag == App
        return sameopenexpr(e,a.a,si,b.a,sj,budget-1) && sameopenexpr(e,a.b,si,b.b,sj,budget-1)
    end
    false
end

# Fully applied inductive families are types with irreducible heads.
@inline function distinctfamilies(e::ExportEnv,@nospecialize(a::Value),@nospecialize(b::Value),ah::VConst,bh::VConst)
    ah.name != bh.name || return false
    left = get(e.families,ah.name,nothing)
    isnothing(left) && return false
    right = get(e.families,bh.name,nothing)
    isnothing(right) && return false
    (a isa VApp ? a.arity : 0) == left[1]+left[2] &&
        (b isa VApp ? b.arity : 0) == right[1]+right[2]
end

# Use proof irrelevance before unfolding terms whose heads establish that
# their values inhabit Prop. The comparison still checks both proof types.
@inline function knownproofhead(e::ExportEnv,@nospecialize(h::Value))
    if h isa VConst
        return h.name in e.proofheads
    elseif h isa VVar
        ty = h.ty
        head = headval(ty)
        if head isa VConst
            return get(e.predicates,head.name,-1) == (ty isa VApp ? ty.arity : 0)
        elseif head isa VVar && ty === head && head.ty isa VSort
            return ueq(e.universes,head.ty.level,ZERO)
        end
    elseif h isa VProj
        st = get(e.structures,h.name,nothing)
        return !isnothing(st) && !iszero((e.proofargs[st.ctor] >> (st.nparams+h.index)) & 1)
    end
    false
end

# For a suspended application of a known proof constant, its type can
# establish equality without materializing the application spine.
function suspendedproof(e::ExportEnv,thunk::Delayed)
    isnothing(thunk.result) || return false
    node = e.nodes[thunk.expr]
    for _ in 1:16
        if node.tag == ConstTerm
            return node.a in e.proofheads
        elseif node.tag != App
            break
        end
        node = e.nodes[node.a]
    end
    false
end

function comparecore(e::ExportEnv,a::Value,b::Value,k::Int,proofs::Bool)::Bool
    Base.@nospecialize a b
    while true
        e.speculative && e.fuel < 32 && return false
        fastsame(e,a,b,6) && return true
        if a isa Delayed && b isa Delayed && a.expr == b.expr &&
           samelevels(e,a.expr,a.scope,b.scope)
            speculate(equalcaptures,e,a.expr,a.scope.ctx,b.scope.ctx,k,0) && return true
        end
        if a isa Delayed && b isa Delayed && a.expr != b.expr
            na,nb = e.nodes[a.expr],e.nodes[b.expr]
            if na.tag == App && nb.tag == App && (isnothing(a.result) || isnothing(b.result))
                budget = 8
                sameopenexpr(e,na.a,a.scope,nb.a,b.scope,budget) &&
                    sameopenexpr(e,na.b,a.scope,nb.b,b.scope,budget) && return true
            end
        end
        if proofs && !isnothing(e.valuedomains) &&
           ((a isa Delayed && suspendedproof(e,a)) || (b isa Delayed && suspendedproof(e,b)))
            ta,tb = neutraltype(e,a),neutraltype(e,b)
            if !isnothing(ta) && !isnothing(tb)
                return compareval(e,ta,tb,k;proofs=false)
            end
        end
        a,b = force(a),force(b)
        a === b && return true
        ah,bh = headval(a),headval(b)
        ah isa VConst && bh isa VConst && ah.name != bh.name &&
            (e.speculative || e.fuel < e.switchfuel) && distinctfamilies(e,a,b,ah,bh) && return false
        e.parametersfirst && constructorclash(e,a,b,2) && return false
        e.convdepth > e.convlimit && decline("conversion depth limit")
        if e.parametersfirst && a isa VConst && b isa VApp && e.declarations[a.name].body != 0
            speculate(meetconstant,e,a,b) && return true
        elseif e.parametersfirst && b isa VConst && a isa VApp && e.declarations[b.name].body != 0
            speculate(meetconstant,e,b,a) && return true
        end
        if a isa VApp && b isa VApp && a.arity == b.arity == 2 &&
           ah isa VConst && bh isa VConst && ah.name == bh.name && get(e.native,ah.name,:none) === :add &&
           !e.speculative
            result = speculate(sameoffset,e,a,b)
            result isa Some && return something(result)
        end
        if proofs && (knownproofhead(e,ah) || knownproofhead(e,bh))
            ta,tb = neutraltype(e,a),neutraltype(e,b)
            if !isnothing(ta) && !isnothing(tb)
                return compareval(e,ta,tb,k;proofs=false)
            end
        end
        if ah isa VProj && bh isa VProj && ah.name == bh.name && ah.index == bh.index
            if a isa VProj && b isa VProj
                speculate(projectioneq,e,a,b,k) && return true
            elseif a isa VApp && b isa VApp && a.arity == b.arity
                # A short outer probe leaves room to reduce the selected
                # fields directly when comparing their sources is expensive.
                if e.speculative
                    projectedapps(e,a,b,k) && return true
                elseif runprobe(projectedapps,e,min(e.probelimit,512),a,b,k)
                    return true
                end
            end
        end
        if a isa VProj
            next = unfold(e,a)
            if !isnothing(next)
                a = next
                continue
            end
        end
        if b isa VProj
            next = unfold(e,b)
            if !isnothing(next)
                b = next
                continue
            end
        end
        if a isa VString && b isa VString && a.text == b.text
            return true
        elseif a isa VNat && b isa VNat
            return a.value == b.value
        elseif a isa VSort && b isa VSort
            return ueq(e.universes,a.level,b.level)
        elseif a isa VConst && b isa VConst && a.name == b.name
            all(ueq(e.universes,i,j) for (i,j) in zip(a.levels,b.levels)) && return true
        elseif a isa VApp && b isa VApp && a.arity == b.arity
            ah,bh = a.head,b.head
            # Church iteration can expose thousands of applications of the
            # same local function. Congruence proves equality if their tails
            # agree. Other conversion rules still apply if the tails differ.
            if a.arity == 1 && ah isa VVar && ah === bh
                x,y = a,b
                n = 0
                while x isa VApp && y isa VApp && x.fn === ah && y.fn === ah
                    x,y = force(x.arg),force(y.arg)
                    x === y && return true
                    n += 1
                end
                n > 1 && compareval(e,x,y,k) && return true
            end
            if e.convdepth >= 64 && ah isa VConst && samehead(e,ah,bh)
                ctor = get(e.datactors,ah.name,nothing)
                # Compare long constructor tails iteratively. The prefix fixes
                # the dependent type of the final field before we advance.
                if !isnothing(ctor) && a.arity == ctor[2] && ctor[1] < ctor[2] <= 64 &&
                   sameargs(e,a.fn,b.fn,k)
                    a,b = a.arg,b.arg
                    proofs = true
                    continue
                end
            end
            if samehead(e,ah,bh)
                # A long conversion can spend its budget on a dependent
                # argument before comparing the parameters that determine it.
                # Speculative probes have their own, much smaller fuel budget.
                mask = proofs && ah isa VConst ? e.proofargs[ah.name] : UInt64(0)
                if ah isa VConst
                    ctor = get(e.datactors,ah.name,nothing)
                    if !isnothing(ctor) && a.arity == ctor[2] <= 64
                        # Compare saturated data constructors in parameter order.
                        return sameargs(e,a,b,k,mask)
                    end
                end
                decl = ah isa VConst ? e.declarations[ah.name] : nothing
                if !isnothing(decl) && !e.forwardcongruence
                    projection = decl.projection
                    if !isnothing(projection) && projection.count < a.arity <= 32
                        left = spinearg(a,projection.argument)
                        right = spinearg(b,projection.argument)
                        # Comparing the selected functions can discard most of
                        # the fields of two different structure instances.
                        if !fastsame(e,left,right,4)
                            a,b = delta(e,a),delta(e,b)
                            continue
                        end
                    end
                end
                if !isnothing(decl) && !iszero(decl.unusedargs) && a.arity >= decl.lambdas
                    probecongruence(e,a,b,k,decl.unusedargs) && return true
                end
                if (parametersfirst(e) || e.forwardcongruence) && !isnothing(decl) && decl.body != 0
                    probecongruence(e,a,b,k,mask) && return true
                elseif e.forwardcongruence && sameargs(e,a,b,k,mask)
                    return true
                else
                    x,y = a,b
                    while x isa VApp && y isa VApp
                        # Earlier arguments must also agree before accepting:
                        # they instantiate the common type of each proof.
                        if iszero((mask >> (x.arity-1)) & 1)
                            compareval(e,x.arg,y.arg,k) || break
                        end
                        x,y = x.fn,y.fn
                    end
                    !(x isa VApp) && return true
                end
            end
        elseif a isa VProj && b isa VProj && a.name == b.name && a.index == b.index
            compareval(e,a.source,b.source,k) && return true
        elseif a isa VBinder && b isa VBinder && a.pi == b.pi
            compareval(e,a.dom,b.dom,k) || return false
            captureseq(e,a.closure,b.closure,k) && return true
            x = VVar(k,a.dom)
            return compareval(e,enter(e,a,x),enter(e,b,x),k+1)
        end
        ah,bh = headval(a),headval(b)
        if bh isa VProj && a isa Union{VApp,VConst} && deltaheight(e,a) >= 0
            next = unfold(e,b)
            if !isnothing(next)
                b = next
                continue
            end
        end
        # Keep native arithmetic folded while the other side can expose
        # the same operation. Its operands may be expensive closed terms.
        if ah isa VConst && bh isa VConst && ah.name != bh.name
            lnum = a isa VApp && a.arity == 2 && haskey(e.native,ah.name)
            rnum = b isa VApp && b.arity == 2 && haskey(e.native,bh.name)
            if lnum && !rnum && deltaheight(e,b) >= 0
                step = speculate(unfold,e,b)
                if step isa Value
                    b = step
                    continue
                end
            elseif rnum && !lnum && deltaheight(e,a) >= 0
                step = speculate(unfold,e,a)
                if step isa Value
                    a = step
                    continue
                end
            end
        end
        if ah isa VConst && bh isa VConst
            lh,rh = deltaheight(e,a),deltaheight(e,b)
            if lh == rh && lh >= 0
                a,b = delta(e,a),delta(e,b)
                continue
            end
        end
        if ah isa VConst && bh isa VConst && e.declarations[bh.name].body != 0 &&
           e.declarations[bh.name].height > e.declarations[ah.name].height
            bv = unfold(e,b)
            if !isnothing(bv)
                b = bv
                continue
            end
        end
        if preferother(e,a,b)
            bv = speculate(unfold,e,b)
            if bv isa Value
                b = bv
                continue
            end
        end
        av = unfold(e,a)
        if !isnothing(av)
            a = av
            continue
        end
        bv = unfold(e,b)
        if !isnothing(bv)
            b = bv
            continue
        end
        break
    end
    if a isa VBinder && !a.pi
        x = VVar(k,a.dom)
        return compareval(e,enter(e,a,x),applyval(e,b,x),k+1)
    elseif b isa VBinder && !b.pi
        x = VVar(k,b.dom)
        return compareval(e,applyval(e,a,x),enter(e,b,x),k+1)
    elseif a isa VApp && b isa VApp && (a.arity != b.arity || !samehead(e,a.head,b.head)) &&
           compareval(e,a.fn,b.fn,k) && compareval(e,a.arg,b.arg,k)
        return true
    end
    if a isa VNat || b isa VNat
        a isa VNat || return compareval(e,b,a,k;proofs)
        n = numeral(e,b)
        return !isnothing(n) && a.value == n
    end
    if proofs
        ty = neutraltype(e,a)
        if !isnothing(ty)
            # A universally quantified proposition is itself in Prop. Its
            # semantic type is a Pi closure, which has no neutral head.
            sort = ty isa VBinder && ty.pi ? VSort(valuesort(e,ty)) : neutraltype(e,ty)
            if !isnothing(sort)
                sort = whnf(e,sort)
                if sort isa VSort && ueq(e.universes,sort.level,ZERO)
                    other = neutraltype(e,b)
                    return !isnothing(other) && compareval(e,ty,other,k;proofs=false)
                end
            end
            family = headval(whnf(e,ty))
            if family isa VConst
                st = get(e.structures,family.name,nothing)
                if !isnothing(st) && !st.indexed && !st.recursive
                    other = neutraltype(e,b)
                    if !isnothing(other) && (st.nfields == 0 ||
                       headval(a) isa VConst && headval(a).name == st.ctor ||
                       headval(b) isa VConst && headval(b).name == st.ctor)
                        compareval(e,ty,other,k;proofs=false) || return false
                        for i in 0:st.nfields-1
                            left = whnf(e,VProj(family.name,i,a))
                            right = whnf(e,VProj(family.name,i,b))
                            compareval(e,left,right,k) || return false
                        end
                        return true
                    end
                end
            end
        end
    end
    false
end
function neutraltype(e::ExportEnv,v::Value)::Union{Nothing,Value}
    Base.@nospecialize v
    cache = e.valuedomains
    if !isnothing(cache) && v isa Union{VApp,VProj,Delayed,VConst}
        prior = get(cache,v,v)
        prior === v || return prior
        ty = inferneutraltype(e,v)
        isnothing(ty) || (cache[v] = ty)
        return ty
    end
    inferneutraltype(e,v)
end

function inferneutraltype(e::ExportEnv,v::Value)::Union{Nothing,Value}
    Base.@nospecialize v
    v isa Delayed && return infer(e,v.expr,v.scope,false)
    v isa VVar && return v.ty
    v isa VNat && return VConst(first(e.nat),NOLEVELS)
    v isa VString && return VConst(first(e.stringops),NOLEVELS)
    v isa VBinder && !v.pi && return VBinder(true,v.dom,Closure(v.closure.body,v.closure.scope,true))
    if v isa VConst
        d = e.declarations[v.name]
        return evaluate(e,d.ty,Scope(nothing,d.params,v.levels))
    elseif v isa VApp
        f = neutraltype(e,v.fn)
        isnothing(f) && return nothing
        f = whnf(e,f)
        f isa VBinder && f.pi && return enter(e,f,v.arg)
    elseif v isa VProj
        t = neutraltype(e,v.source)
        isnothing(t) || return projectiontype(e,v.name,v.index,v.source,t)
    end
    nothing
end
struct BodyCheck <: PendingCheck
    expr::Int32
    scope::Scope
    expected::Value
end

# A lambda nested inside an application can start another bidirectional
# check. Bound the native stack while keeping all body obligations inside
# the current declaration. Expression references always point backwards.
function checkdeepbody(e::ExportEnv,id,s::Scope,@nospecialize(ty::Value))
    item = BodyCheck(id,s,ty)
    todo = e.pendingchecks
    if !isnothing(todo)
        push!(todo,item)
        return
    end
    todo = PendingCheck[item]
    e.pendingchecks = todo
    try
        while !isempty(todo)
            body = pop!(todo)::BodyCheck
            checkterm(e,body.expr,body.scope,body.expected)
        end
    finally
        e.pendingchecks = nothing
    end
end

function checkterm(e::ExportEnv,id,s,ty::Value)
    Base.@nospecialize ty
    n = e.nodes[id]
    if n.tag == Lam && ty isa VBinder && ty.pi
        closed = e.facts[id].support == 0
        shared = e.facts[id].uses == 2
        key = (id,closed ? termsubstid(e,id,s) : Int32(0))
        captured = !closed && shared && e.facts[id].support <= 63
        known = if captured
            slot,cachekey,binding,bits = capturekey(e,id,s,e.opentypes)
            captureget(e.opentypes,slot,cachekey,binding,bits)
        elseif closed
            get(e.checkedtypes,key,nothing)
        else
            localcached(s,:checked,id)
        end
        if !isnothing(known)
            compareval(e,known,ty,depth(s.ctx)) || reject("lambda type mismatch at expression $(id-1)")
            return
        end
        sortof(e,n.a,s)
        dom = evaluate(e,n.a,s)
        compareval(e,dom,ty.dom,depth(s.ctx)) || reject("lambda domain mismatch at expression $(id-1)")
        ctx = freshbinding(e,s.ctx,dom)
        inner = rescope(s,ctx)
        expected = enter(e,ty,ctx.val)
        if e.binderdepth >= 128
            checkdeepbody(e,n.b,inner,expected)
        else
            e.binderdepth += 1
            try
                checkterm(e,n.b,inner,expected)
            finally
                e.binderdepth -= 1
            end
        end
        # Retain the inferred type in its original scope. The expected type
        # may mention locals from the caller even when the lambda is closed.
        if closed
            e.checkedtypes[key] = VBinder(true,dom,Closure(n.b,rescope(s,nothing),true))
        elseif shared
            val = VBinder(true,dom,Closure(n.b,s,true))
            if captured
                captureput!(e.opentypes,slot,cachekey,binding,val)
            else
                localremember!(s,:checked,id,val)
            end
        end
        return
    end
    actual = infer(e,id,s)
    compareval(e,actual,ty,depth(s.ctx)) || reject("type mismatch at expression $(id-1)")
end
# A predicate has a telescope ending in Sort 0. Record only syntactically
# definite proof positions; aliases and universe-dependent cases use conversion.
function predicatearity(e::ExportEnv,id)
    arity = 0
    n = e.nodes[id]
    while n.tag == Pi
        arity += 1
        n = e.nodes[n.b]
    end
    n.tag == SortTerm && n.a == ZERO ? arity : -1
end
# Identify the arguments unused by the body and by the domains of all
# retained arguments. The domain closure lets congruence compare retained
# arguments at the same dependent types even when a skipped argument differs.
function irrelevantargs(e::ExportEnv,body)
    body == 0 && return (UInt64(0),UInt8(0))
    n = e.nodes[body]
    n.tag == Lam || return (UInt64(0),UInt8(0))
    domains = UInt64[]
    while n.tag == Lam
        length(domains) < 64 || return (UInt64(0),UInt8(0))
        push!(domains,e.facts[n.a].mask)
        body = n.b
        n = e.nodes[body]
    end
    count = length(domains)
    used = bitreverse(e.facts[body].mask) >> (64-count)
    for i in count:-1:2
        if !iszero((used >> (i-1)) & 1)
            used |= bitreverse(domains[i]) >> (65-i)
        end
    end
    ((typemax(UInt64) >> (64-count)) & ~used,UInt8(count))
end

function proofdomain(e::ExportEnv,id,locals)
    n = e.nodes[id]
    if n.tag == Pi
        push!(locals,predicatearity(e,n.a))
        proof = proofdomain(e,n.b,locals)
        pop!(locals)
        return proof
    end
    arity = 0
    firstarg = Int32(0)
    while n.tag == App
        arity += 1
        firstarg = n.b
        n = e.nodes[n.a]
    end
    if n.tag == ConstTerm
        if arity == 2 && n.a in e.typewrappers
            return proofdomain(e,firstarg,locals)
        end
        return get(e.predicates,n.a,-1) == arity
    end
    n.tag == Bound && n.a < length(locals) && locals[end-n.a] == arity
end
function recordtelescope!(e::ExportEnv,id)
    d = e.declarations[id]
    # A checked two-argument identity such as autoParam leaves the type
    # unchanged. Recognize its actual body before recording proof positions.
    if d.body != 0
        outer = e.nodes[d.body]
        if outer.tag == Lam
            inner = e.nodes[outer.b]
            if inner.tag == Lam
                result = e.nodes[inner.b]
                result.tag == Bound && result.a == 1 && push!(e.typewrappers,id)
            end
        end
    end
    ty = d.ty
    arity = predicatearity(e,ty)
    arity >= 0 && (e.predicates[id] = arity)
    n = e.nodes[ty]
    n.tag == Pi || return
    locals = Int[]
    mask = UInt64(0)
    while n.tag == Pi && length(locals) < 64
        proofdomain(e,n.a,locals) && (mask |= UInt64(1) << length(locals))
        push!(locals,predicatearity(e,n.a))
        n = e.nodes[n.b]
    end
    e.proofargs[id] = mask
end

function checkdecl!(e::ExportEnv,kind,data,checkbody=true)
    # Omega and other reflection proofs can contain tens of thousands of
    # checked nodes. Give large declaration blocks a proportional budget.
    newnodes = length(e.nodes)-e.previousnodes
    budget = clamp(512 * newnodes,5_000_000,80_000_000)
    e.previousnodes = length(e.nodes)
    ordinary = kind in ("def","thm","opaque","axiom")
    firstbudget = ordinary && newnodes < 32768 ? min(budget,750_000) : budget
    # Very large bodies revisit open expressions under many bindings. Isolate
    # their evaluations so the next declaration can reuse the ordinary table.
    previous = e.openvalues
    if newnodes >= 32768 && kind in ("def","thm","opaque")
        e.openvalues = CaptureCache(max(length(previous.keys),32768))
    end
    try
        e.retryconversion = kind == "thm"
        try
            verifydecl!(e,kind,data,firstbudget,checkbody)
        finally
            e.retryconversion = false
        end
    catch err
        # A reducible applied constant can be compared by congruence or by
        # unfolding. Retry the ordinary declaration from fresh conversion caches
        # when the first choice exhausts its budget before publishing it.
        err isa Verdict && err.code == 2 && err.message in
            ("conversion step limit","conversion depth limit","beta reduction limit") &&
            ordinary || rethrow()
        previouslimit = e.probelimit
        previousdepth = e.convlimit
        if err.message == "conversion depth limit"
            # Some open arithmetic conversions need thousands of congruence
            # frames. Use the larger bound only for the resource retry.
            e.convlimit = max(previousdepth,4096)
        end
        try
            # A small declaration may demand a long closed computation.
            multiplier = err.message == "beta reduction limit" ? 4 : 2
            retrybudget = min(multiplier*budget,80_000_000)
            shortprobe = min(previouslimit,64)
            # Short probes favor unfolding. Long probes can establish
            # congruence without expanding large dependent arguments.
            wideprobe = max(previouslimit,16384)
            # Try forward congruence before replaying the longer strategies.
            # The bounded trial can leave the original retry order in charge.
            forwardtrial = 5_000_000
            for (limit,order,forward,steps) in (
                (shortprobe,true,false,1_500_000),
                (wideprobe,true,false,750_000),
                (previouslimit,true,false,750_000),
                (shortprobe,false,false,1_500_000),
                (shortprobe,false,true,forwardtrial),
                (shortprobe,true,false,retrybudget),
                (previouslimit,false,false,budget),
                (previouslimit,true,false,retrybudget),
                (wideprobe,true,false,retrybudget),
                (shortprobe,false,false,min(4*budget,80_000_000)),
                (shortprobe,false,true,min(8*budget,80_000_000)),
            )
                e.parametersfirst = order
                e.forwardcongruence = forward
                e.probelimit = limit
                if !order
                    resetgroupcache!(e)
                    empty!(e.evaluations)
                    empty!(e.checkedtypes)
                end
                try
                    return verifydecl!(e,kind,data,steps,checkbody)
                catch retryerr
                    if forward && steps == forwardtrial
                        retryerr isa Verdict && retryerr.code in (1,2) || rethrow()
                    else
                        retryerr isa Verdict && retryerr.code == 2 &&
                            retryerr.message in ("conversion step limit","conversion depth limit","beta reduction limit") &&
                            !forward || rethrow()
                    end
                    if retryerr.message == "conversion depth limit"
                        e.convlimit = max(e.convlimit,4096)
                    end
                    haskey(e.declarations,name(e,data["name"])) && rethrow()
                end
            end
        finally
            e.probelimit = previouslimit
            e.convlimit = previousdepth
            e.parametersfirst = false
            e.forwardcongruence = false
        end
    finally
        e.openvalues = previous
    end
end
function clearslots!(table,slots)
    for i in slots
        table[i] = nothing
    end
    empty!(slots)
end
function clearapplications!(e::ExportEnv)
    for i in e.appslots
        @inbounds e.apphashes[i] = 0
        @inbounds e.applications[i] = nothing
    end
    empty!(e.appslots)
end
function resetgroupcache!(e::ExportEnv)
    fill!(e.probemisses,nothing)
    fill!(e.congruencemisses,nothing)
    clearslots!(e.freshbindings,e.freshslots)
    empty!(e.delayed)
    clearequivalences!(e)
    domains = e.valuedomains
    isnothing(domains) || empty!(domains)
    clearapplications!(e)
    clearcaptures!(e.openvalues)
    clearcaptures!(e.openthunks)
    clearcaptures!(e.opentypes)
end
function trimcache!(e::ExportEnv)
    length(e.equalvalues) > 65536 && clearequivalences!(e)
    cache = e.valuedomains
    !isnothing(cache) && length(cache) > length(cache.keys) ÷ 2 && empty!(cache)
    length(e.appslots) > length(e.applications) ÷ 2 && clearapplications!(e)
    length(e.freshslots) > length(e.freshbindings) ÷ 2 && clearslots!(e.freshbindings,e.freshslots)
end
function verifydecl!(e::ExportEnv,kind,data,budget,checkbody=true)
    # A failed earlier attempt may leave its conversion frames counted.
    e.convdepth = 0
    e.probeepoch += 1
    # Closed terms are keyed by expression and universe substitution. Ordinary
    # declarations extend the environment without changing existing meanings.
    # Inductive and quotient groups install reduction rules during checking.
    installs_rules = kind in ("inductive","quot")
    if installs_rules || e.parametersfirst
        empty!(e.evaluations)
        empty!(e.checkedtypes)
    end
    # Checked ordinary declarations only extend the environment. Reuse
    # semantic values between them until the tables retain a sizeable graph.
    # A retry or a group with provisional reduction rules starts fresh.
    if installs_rules || e.parametersfirst
        resetgroupcache!(e)
    else
        trimcache!(e)
    end
    e.switchfuel = budget
    e.fuel = budget
    e.betas = budget
    if installs_rules
        result = kind == "inductive" ? inductive!(e,data) : quotient!(e,data)
        resetgroupcache!(e)
        empty!(e.evaluations)
        empty!(e.checkedtypes)
        return result
    end
    kind in ("def","thm","axiom","opaque") || decline("unsupported declaration: $kind")
    get(data,"isUnsafe",false) == false && get(data,"safety","safe") == "safe" ||
        decline("unsafe or partial declaration")
    id = name(e,data["name"])
    id != 1 && !haskey(e.declarations,id) || reject("duplicate or anonymous declaration")
    params = names(e,data["levelParams"])
    allunique(params) && !(1 in params) || reject("invalid universe parameters")
    us = Int32[universe!(e.universes,LParam,p) for p in params]
    s = Scope(nothing,params,us)
    ty = term(e,data["type"])
    lev = sortof(e,ty,s)
    body = Int32(0)
    if kind != "axiom"
        value = term(e,data["value"])
        if kind == "thm"
            ueq(e.universes,lev,ZERO) || reject("theorem type is not a proposition")
        end
        if checkbody || kind == "def"
            checkterm(e,value,s,evaluate(e,ty,s))
        end
        kind == "def" && (body = value)
    end
    hint = get(data,"hints","opaque")
    height = hint isa AbstractDict ? Int(nat(hint["regular"]))+1 : hint == "abbrev" ? typemax(Int) : 0
    unused,lambdas = irrelevantargs(e,body)
    e.declarations[id] = Declaration(params,ty,body,height,projectionbody(e,body),casesbody(e,body),unused,lambdas)
    ueq(e.universes,lev,ZERO) && push!(e.proofheads,id)
    if body != 0
        certifyop!(e,id)
        certifylist!(e,id)
    end
end
