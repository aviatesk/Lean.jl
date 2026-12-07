# Type inference. `infer` types an expression in an environment of values;
# with `check` it also verifies the expression. `valuetype` types a value.

# Checked results also depend on the declared universe parameters.
@inline function infersub(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Int32
    leveldependent(n) || return IDSUB
    check ? e.paramsid : sub
end

@cycleinline function infer(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    n = @inbounds e.nodes[id]
    if n.tag == Bound
        v = envget(e, env, n.a)
        return @boundtype(e, v)
    end
    n.tag == App && !isclosed(n) && return inferopen(e, id, n, env, sub, check)
    key, h = evalkey(n, id, env, infersub(e, n, sub, check))
    known = check ? getvalue(e, Val(:checked), key, h) : getvalue(e, Val(:inferred), key, h)
    isnone(known) || return known
    infermiss(e, id, n, env, sub, check, key, h)
end
# Kept out of line so the memo hit path of `infer` stays small.
@noinline function infermiss(
    e::ExportEnv,
    id::Int32,
    n::Node,
    env::Env,
    sub::Int32,
    check::Bool,
    key::Key,
    h::UInt64
)::Value
    check || (known = checkedtype(e, id, n, env, sub); isnone(known) || return known)
    # A binder reads only some slots of its scope, and scopes that agree on them share one result.
    inner = n.tag in (Lam, Pi, LetTerm) && !isclosed(n) ? trim(e, env, id) : env
    inner == env && return inferstore!(e, key, h, infernode(e, id, n, isclosed(n) ? EMPTY : env, sub, check), check)
    key2, h2 = evalkey(n, id, inner, infersub(e, n, sub, check))
    known = check ? getvalue(e, Val(:checked), key2, h2) : getvalue(e, Val(:inferred), key2, h2)
    isnone(known) && (known = inferstore!(e, key2, h2, infernode(e, id, n, inner, sub, check), check))
    inferstore!(e, key, h, known, check)
end
@inline function inferstore!(e::ExportEnv, key::Key, h::UInt64, v::Value, check::Bool)::Value
    check ? putvalue!(e, Val(:checked), key, h, v) : putvalue!(e, Val(:inferred), key, h, v)
end
# A checked type is the type unchecked inference would compute under the identity substitution.
function checkedtype(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32)::Value
    leveldependent(n) && sub != IDSUB && return NONE
    key, h = evalkey(n, id, env, infersub(e, n, IDSUB, true))
    getvalue(e, Val(:checked), key, h)
end
@cycleinline function inferspine(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    base = length(e.exprstack)
    n = @inbounds e.nodes[id]
    while n.tag == App
        pushstack!(e, Val(:exprstack), n.b)
        id = n.a
        n = @inbounds e.nodes[id]
    end
    last = length(e.exprstack)
    if check && n.tag == Lam
        t, last = inferredex(e, id, n, env, sub, e.exprstack[last]), last - 1
    else
        t = @infer(e, id, env, sub, check)
    end
    for i = last:-1:base+1
        t = inferarg(e, t, e.exprstack[i], env, sub, check)
    end
    truncate!(e.exprstack, base)
    t
end
@cycleinline function infernode(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    tick!(e)
    n.tag == App && return @inferspine(e, id, env, sub, check)
    n.tag == Lam && return inferlambda(e, id, n, env, sub, check)
    n.tag == Pi && return inferpi(e, n, env, sub, check)
    n.tag == LetTerm && return inferlet(e, n, env, sub, check)
    if n.tag == Proj
        check && infer(e, n.c, env, sub, true)
        return projtype(e, n.a, n.b, @evaluate(e, n.c, env, sub))
    end
    n.tag == Annot && return infer(e, n.a, env, sub, check)
    inferleaf(e, n, sub, check)
end
# As in `evalopen`, a scope that agrees with the last one on every slot
# the application reads has the same type.
function inferopen(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    isempty(env) && reject("free de Bruijn index")
    # Expression IDs are positive Int32s, leaving their high bit for `check`.
    key = nodeword(id, infersub(e, n, sub, check)) | (UInt64(check) << 63)
    h = scopehash(key)
    last = memoget(table(e, Val(:inferagrees)), key, h)
    if !iszero(last)
        previous = Env(last >> 32)
        previous == env && return Value(last % UInt32)
        f = @inbounds e.facts[id]
        f.support <= 64 && agree(e, previous, env, f.mask) && return Value(last % UInt32)
    end
    v = @infernode(e, id, n, env, sub, check)
    memoput!(table(e, Val(:inferagrees)), key, h, UInt64(word(env)) << 32 | word(v)) &&
        growtable!(e, Val(:inferagrees))
    v
end
infer(e::ExportEnv, id::Integer, s::Scope, check::Bool = true) = infer(e, Int32(id), s.env, s.sub, check)

# Constants, sorts and literals; kept out of line with their allocations.
@noinline function inferleaf(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Value
    n.tag == ConstTerm && return inferconst(e, n, sub, check)
    n.tag == SortTerm && return infersort(e, n.a, sub, check)
    n.tag == NatLit && return naturals(e)
    n.tag == StrLit && return strings(e)
    decline("inference of $(n.tag)")
end
function naturals(e::ExportEnv)::Value
    first(e.nat) != 0 || decline("natural literal without validated Nat")
    mkconst(e, first(e.nat), Int32(1))
end
function strings(e::ExportEnv)::Value
    stringops!(e)
    mkconst(e, first(e.stringops), Int32(1))
end
function infersort(e::ExportEnv, level::Int32, sub::Int32, check::Bool)::Value
    check && checklevel(e, level)
    mksort(e, universe!(e.universes, LSucc, instantiatelevel(e, level, sub)))
end
function inferconst(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Value
    d = get(e.declarations, n.a, nothing)
    isnothing(d) && undeclared(e, n.a)
    levels = levellist(e, n.b)
    length(levels) == length(declparams(e, d)) || reject("universe arity mismatch")
    check && foreach(l -> checklevel(e, l), levels)
    consttype(e, mkconst(e, n.a, instantiate(e, n.b, sub)))
end
# Every universe parameter must be declared by the checked declaration.
function checklevel(e::ExportEnv, level::Int32)
    e.universes.hasparams[level] || return
    n = e.universes.nodes[level]
    n.tag == LParam && (n.a in e.params || reject("unbound universe parameter"))
    n.tag in (LSucc, LMax, LIMax) && checklevel(e, n.a)
    n.tag in (LMax, LIMax) && checklevel(e, n.b)
    nothing
end
function consttype(e::ExportEnv, c::Value)::Value
    known = gettype(e, c)
    isnone(known) || return known
    name, levels = constname(e, c), constlevels(e, c)
    d = get(e.declarations, name, nothing)
    isnothing(d) && undeclared(e, name)
    ty = evaluate(e, d.ty, scope(e, d.paramsid, levels))
    settype!(e, c, ty)
end

# A local standing for a binder of type `dom` at the current depth. Sibling
# scopes reuse it; nested scopes have a different depth.
function binderlocal(e::ExportEnv, dom::Value)::Value
    depth = e.depth
    # A bounded last-domain window accelerates, but never replaces, interning.
    if depth < LOCAL_HISTORY
        last = @inbounds e.store.localhistory[depth+1]
        if last >> 32 == word(dom)
            return Value(last % UInt32)
        end
    end
    key = LocalKey(depth, dom)
    h = keyhash(key)
    known = getvalue(e, Val(:locals), key, h)
    v = isnone(known) ? putvalue!(e, Val(:locals), key, h, mkvar(e, depth, dom)) : known
    if depth < LOCAL_HISTORY
        @inbounds e.store.localhistory[depth+1] = nodeword(ordinal(dom), ordinal(v))
    end
    v
end
function underbinder(e::ExportEnv, body::Int32, env::Env, sub::Int32, dom::Value, check::Bool)::Value
    x = readszero(@inbounds e.nodes[body]) ? binderlocal(e, dom) : UNUSED
    inferboundbody(e, body, env, sub, x, check)
end

# A failed check abandons the declaration and a failed probe restores the
# depth, so the depth needs no exception handler here.
@inline function inferboundbody(e::ExportEnv, body::Int32, env::Env, sub::Int32, x::Value, check::Bool)::Value
    e.depth += 1
    t = infer(e, body, pushenv(e, env, x), sub, check)
    e.depth -= 1
    t
end
function inferlambda(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    check && sortof(e, n.a, env, sub, true)
    dom = @evaluate(e, n.a, env, sub)
    check && underbinder(e, n.b, env, sub, dom, true)
    mkbinder(e, true, true, n.b, dom, trim(e, env, id), sub)
end
function inferpi(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    s1 = sortof(e, n.a, env, sub, check)
    dom = readszero(@inbounds e.nodes[n.b]) ? @evaluate(e, n.a, env, sub) : UNUSED
    s2 = @ensuresort(e, underbinder(e, n.b, env, sub, dom, check))
    mksort(e, universe!(e.universes, LIMax, s1, s2))
end
function inferlet(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if check
        sortof(e, n.a, env, sub, true)
        @defeq(e, infer(e, n.b, env, sub, true), @evaluate(e, n.a, env, sub)) || reject("let value type mismatch")
    end
    value = readszero(@inbounds e.nodes[n.c]) ? @evaluate(e, n.b, env, sub) : UNUSED
    infer(e, n.c, pushenv(e, env, value), sub, check)
end
# Check the lambda under a generic local before specializing the inferred type.
function inferredex(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, arg::Int32)::Value
    tick!(e)
    sortof(e, n.a, env, sub, true)
    dom = @evaluate(e, n.a, env, sub)
    reads = readszero(@inbounds e.nodes[n.b])
    localvar = reads ? binderlocal(e, dom) : UNUSED
    bodytype = inferboundbody(e, n.b, env, sub, localvar, true)
    @defeq(e, infer(e, arg, env, sub, true), dom) || mismatch(arg)
    isopen(e, bodytype) || return bodytype
    bodytype == localvar && return @evaluate(e, arg, env, sub)
    p = mkbinder(e, true, true, n.b, dom, trim(e, env, id), sub)
    @instpi(e, p, reads ? @evaluate(e, arg, env, sub) : UNUSED)
end

# A failed argument check, reported out of line.
@noinline mismatch(arg::Int32) = reject("type mismatch at expression $(arg-1)")
function inferarg(e::ExportEnv, t::Value, arg::Int32, env::Env, sub::Int32, check::Bool)::Value
    p = @topi(e, t)
    fields = rec(e, p)
    if check
        n = @inbounds e.nodes[arg]
        if n.tag == Bound
            v = envget(e, env, n.a)
            @defeq(e, @boundtype(e, v), Value(fields.b)) || mismatch(arg)
            return @instpi(e, p, readszero(@inbounds e.nodes[fields.a]) ? v : UNUSED)
        end
        if n.tag == Lam && ispi(e, Value(fields.b))
            checklambda(e, arg, env, sub, Value(fields.b)) || mismatch(arg)
        else
            @defeq(e, @infer(e, arg, env, sub, true), Value(fields.b)) || mismatch(arg)
        end
    end
    readszero(@inbounds e.nodes[fields.a]) || return @instpi(e, p, UNUSED)
    @instpi(e, p, @evaluate(e, arg, env, sub))
end
# Whether the lambda `id` has the type `want`: each binder domain is compared with the one expected and
# the body is checked against the instantiated codomain, so the lambda's own Pi type is never built.
function checklambda(e::ExportEnv, id::Int32, env::Env, sub::Int32, want::Value)::Bool
    depth = e.depth
    r = checklambdain(e, id, env, sub, want)
    e.depth = depth
    r
end
function checklambdain(e::ExportEnv, id::Int32, env::Env, sub::Int32, want::Value)::Bool
    n = @inbounds e.nodes[id]
    while n.tag == Lam && ispi(e, want)
        tick!(e)
        sortof(e, n.a, env, sub, true)
        dom = @evaluate(e, n.a, env, sub)
        wd = binderdom(e, want)
        dom == wd || @defeq(e, dom, wd) || return false
        reads = readszero(@inbounds e.nodes[n.b])
        x = reads || readszero(@inbounds e.nodes[binderbody(e, want)]) ? binderlocal(e, dom) : UNUSED
        e.depth += 1
        env = pushenv(e, env, reads ? x : UNUSED)
        want = @instpi(e, want, x)
        id = n.b
        n = @inbounds e.nodes[id]
    end
    @defeq(e, infer(e, id, env, sub, true), want)
end
@noinline function reducetopi(e::ExportEnv, t::Value)::Value
    p = whnf(e, t)
    ispi(e, p) || reject("application of a non-function")
    p
end
function sortof(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Int32
    @ensuresort(e, infer(e, id, env, sub, check))
end
sortof(e::ExportEnv, id::Integer, s::Scope, check::Bool = true) = sortof(e, Int32(id), s.env, s.sub, check)

function valuetype(e::ExportEnv, v::Value)::Value
    r = rec(e, v)
    k = r.kind
    k == KVAR && return Value(r.b)
    k in (KSORT, KNAT, KBIGNAT, KSTR) && return leaftype(e, v, k)
    k == KDELAYED && return valuetype(e, @force(e, v))
    k == KCONST && return consttype(e, v)
    k == KAPP && return spinetype(e, v)
    k == KPROJ && return projvaluetype(e, v)
    k == KBINDER || error("type of a sentinel")
    known = gettype(e, v)
    isnone(known) || return known
    settype!(e, v, bindertype(e, v))
end
# Types of sorts and literals, kept out of line with their table updates.
@noinline function leaftype(e::ExportEnv, v::Value, k::UInt8)::Value
    k == KSORT && return mksort(e, universe!(e.universes, LSucc, sortlevel(e, v)))
    k == KSTR ? strings(e) : naturals(e)
end
function spinetype(e::ExportEnv, v::Value)::Value
    known = gettype(e, v)
    isnone(known) || return known
    r = rec(e, v)
    t = valuetype(e, Value(r.a))
    args = e.store.args
    for j = 1:r.c
        p = @topi(e, t)
        @inbounds arg = args[r.b+j]
        t = @instpi(e, p, arg)
    end
    e.nomemo || settype!(e, v, t)
    t
end
function projvaluetype(e::ExportEnv, v::Value)::Value
    known = gettype(e, v)
    isnone(known) || return known
    r = rec(e, v)
    t = projtype(e, r.a, r.b, Value(r.c))
    e.nomemo || settype!(e, v, t)
    t
end
function bindertype(e::ExportEnv, b::Value)::Value
    r = rec(e, b)
    dom = @force(e, Value(r.b))
    r.pi || return mkbinder(e, true, true, r.a, dom, Env(r.c), r.d)
    s1 = @ensuresort(e, valuetype(e, dom))
    x = binderlocal(e, dom)
    e.depth += 1
    s2 = @ensuresort(e, valuetype(e, enter(e, b, x)))
    e.depth -= 1
    mksort(e, universe!(e.universes, LIMax, s1, s2))
end
# The sort of the type of `v`.
valuesort(e::ExportEnv, v::Value)::Int32 = @ensuresort(e, valuetype(e, v))
isprop(e::ExportEnv, ty::Value)::Bool = ueq(e.universes, valuesort(e, ty), ZERO)

# The type of field `index` of `source`, a value of a structure type.
function projtype(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    ty = whnf(e, valuetype(e, source))
    head = headval(e, ty)
    isconst(e, head) && constname(e, head) == name || reject("projection source type mismatch")
    st = get(e.structures, name, nothing)
    isnothing(st) && reject("projection from non-structure")
    st.indexed && reject("projection from non-structure")
    0 <= index < st.nfields || reject("projection index out of bounds")
    args = arguments(e, ty)
    length(args) == st.nparams || reject("projection source type mismatch")
    r = consttype(e, mkconst(e, st.ctor, constlevels(e, head)))
    for x in args
        r = @instpi(e, @topi(e, r), x)
    end
    fieldtype(e, r, name, index, source, isprop(e, ty))
end
function fieldtype(e::ExportEnv, r::Value, name::Int32, index::Int32, source::Value, prop::Bool)::Value
    for i = 0:index-1
        p = @topi(e, r)
        reads = readszero(e.nodes[binderbody(e, p)])
        if reads && prop && !isprop(e, binderdom(e, p))
            usesbound(e, binderbody(e, p), 0) && reject("dependent projection past data in proposition")
            reads = false
        end
        r = @instpi(e, p, reads ? mkproj(e, name, Int32(i), source) : UNUSED)
    end
    p = @topi(e, r)
    prop && !isprop(e, binderdom(e, p)) && reject("data projection from proposition")
    binderdom(e, p)
end

# Masks conservatively saturate for expressions deeper than 64 binders.
# Confirm the dependency before rejecting a projection past data in Prop.
@noinline function usesbound(e::ExportEnv, id::Int32, idx::Int)::Bool
    todo = Tuple{Int32,Int}[(id, idx)]
    seen = Set{Tuple{Int32,Int}}()
    while !isempty(todo)
        item = pop!(todo)
        id, idx = item
        f = e.facts[id]
        idx >= f.support && continue
        idx == f.support - 1 && return true
        idx < 64 && iszero((f.mask >> idx) & 1) && continue
        item in seen && continue
        push!(seen, item)
        boundchildren!(todo, e.nodes[id], idx)
    end
    false
end
function boundchildren!(todo::Vector{Tuple{Int32,Int}}, n::Node, idx::Int)
    if n.tag == App
        push!(todo, (n.a, idx), (n.b, idx))
    elseif n.tag in (Lam, Pi)
        push!(todo, (n.a, idx), (n.b, idx + 1))
    elseif n.tag == LetTerm
        push!(todo, (n.a, idx), (n.b, idx), (n.c, idx + 1))
    elseif n.tag == Proj || n.tag == Annot
        push!(todo, (n.tag == Proj ? n.c : n.a, idx))
    end
    nothing
end
