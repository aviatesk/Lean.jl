# Small helpers of the evaluation, inference and conversion cycle, inlined at their call sites in
# those files (see `@cycleinline`). They precede the cycle so that its functions can use the macros;
# elsewhere they are ordinary calls.

@cycleinline force(e::ExportEnv, v::Value)::Value = isdelayed(e, v) ? forcedelayed(e, v) : v

# Reuse the last value if the current scope agrees on every slot the application
# reads. Remember this scope so a repeated visit can skip the agreement check.
@cycleinline function evalopen(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    key = nodeword(id, sub)
    h = scopehash(key)
    last = memoget(table(e, Val(:agrees)), key, h)
    previous = Env(last >> 32)
    if !iszero(last)
        previous == env && return Value(last % UInt32)
        f = @inbounds e.facts[id]
        if f.support <= 64 && agree(e, previous, env, f.mask)
            scopeput!(table(e, Val(:agrees)), key, h, UInt64(word(env)) << 32 | (last & 0xffffffff))
            return Value(last % UInt32)
        end
    end
    isempty(env) && reject("free de Bruijn index")
    tick!(e)
    v = evalspine(e, id, env, sub)
    scopeput!(table(e, Val(:agrees)), key, h, UInt64(word(env)) << 32 | word(v))
    v
end
# Whether two environments hold the same values in the slots named by `mask`.
function agree(e::ExportEnv, a::Env, b::Env, mask::UInt64)::Bool
    envs = e.store.envs
    while mask != 0 && a != b
        (isempty(a) || isempty(b)) && return false
        ra, rb = (@inbounds envs[ordinal(a)]), (@inbounds envs[ordinal(b)])
        isodd(mask) && ra.head != rb.head && return false
        a, b, mask = ra.tail, rb.tail, mask >> 1
    end
    true
end

# The value of expression `id` in a scope; `n` is its node.
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32, n::Node)::Value
    n.tag == Bound && return envget(e, env, n.a)
    s = leveldependent(n) ? sub : IDSUB
    if isclosed(n)
        env = EMPTY
    elseif n.tag == App
        return @evalopen(e, id, env, s)
    end
    key = EnvKey(id, s, env)
    h = keyhash(key)
    known = getvalue(e, Val(:evals), key, h)
    isnone(known) || return known
    evalmiss(e, id, env, s, key, h)
end
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    n = @inbounds e.nodes[id]
    @evaluate(e, id, env, sub, n)
end

@cycleinline function instdependent(e::ExportEnv, p::Value, arg::Value)::Value
    key = nodeword(ordinal(p), ordinal(arg))
    known, _ = pairlookup(e.tables.insts, key)
    iszero(known) ? newinst(e, p, arg, key) : Value(known)
end
# An untyped Pi caches its argument-independent result in the core column.
# UNUSED distinguishes a dependent codomain from an unexamined one (NONE).
@cycleinline function instpi(e::ExportEnv, p::Value, arg::Value)::Value
    known = getcore(e, p)
    known == UNUSED && return @instdependent(e, p, arg)
    isnone(known) ? instfirst(e, p, arg) : known
end

# Handle identity needs no reduction or cache lookup.
@cycleinline defeq(e::ExportEnv, t::Value, s::Value)::Bool = t == s || defeqdistinct(e, t, s)

@cycleinline boundtype(e::ExportEnv, v::Value) = isvar(e, v) ? vartype(e, v) : valuetype(e, v)

# The reduction of a non-Pi type stays out of line, see `reducetopi`.
@cycleinline topi(e::ExportEnv, t::Value)::Value = ispi(e, t) ? t : reducetopi(e, t)
@cycleinline function ensuresort(e::ExportEnv, t::Value)::Int32
    issort(e, t) && return sortlevel(e, t)
    s = whnf(e, t)
    issort(e, s) || reject("expected a type")
    sortlevel(e, s)
end

@cycleinline function argseq(e::ExportEnv, t::Value, s::Value)::Bool
    skip = irrelevantargs(e, t)
    for i = 1:nargs(e, t)
        i <= IRRELEVANT_LIMIT && isodd(skip >> (i - 1)) && continue
        @defeq(e, argument(e, t, i), argument(e, s, i)) || return false
    end
    true
end
@cycleinline function sameheads(e::ExportEnv, a::Value, b::Value)::Bool
    a == b && return true
    ra, rb = rec(e, a), rec(e, b)
    ra.kind == KCONST && rb.kind == KCONST && return sameconst(e, ra, rb)
    ra.kind == KPROJ && rb.kind == KPROJ || return false
    ra.a == rb.a && ra.b == rb.b && @defeq(e, Value(ra.c), Value(rb.c))
end
@cycleinline function defeqapp(e::ExportEnv, t::Value, s::Value)::Bool
    isapp(e, t) && isapp(e, s) || return false
    nargs(e, t) == nargs(e, s) || return false
    @sameheads(e, apphead(e, t), apphead(e, s)) && @argseq(e, t, s)
end

# Structural comparison does not grow the store, so the argument pool stays valid.
@cycleinline function samespine(e::ExportEnv, a::Rec, b::Rec)::Bool
    a.c == b.c && same(e, Value(a.a), Value(b.a)) || return false
    for i = 1:a.c
        args = e.store.args
        x, y = @inbounds args[a.b+i], args[b.b+i]
        x == y || same(e, x, y) || return false
    end
    true
end
@cycleinline function samebinder(e::ExportEnv, a::Rec, b::Rec)::Bool
    a.pi == b.pi && a.typed == b.typed && a.a == b.a && a.d == b.d || return false
    same(e, Value(a.b), Value(b.b)) && sameenv(e, Env(a.c), Env(b.c))
end

# Compare against the last form unfolded on the opposite side. Equality there
# proves equality of the current forms without repeating that unfolding.
@cycleinline function metpast(e::ExportEnv, t::Value, s::Value, pt::Value, ps::Value)::Bool
    (!isnone(pt) && (s == pt || sameheadprobe(e, s, pt))) ||
        (!isnone(ps) && (t == ps || sameheadprobe(e, t, ps)))
end
# Try the arithmetic shortcuts before inspecting unfoldable heads.
@cycleinline function deltaarithmetic(e::ExportEnv, t::Value, s::Value)::Int
    r = offset(e, t, s)
    r >= 0 ? r : closednat(e, t, s)
end
@cycleinline function unfoldcore(e::ExportEnv, v::Value)::Value
    u = unfold(e, v)
    isnone(u) && error("unfold of a constant without a definition")
    whnfcore(e, u)
end
