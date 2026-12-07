# Weak head reduction. `whnfcore` performs iota, projection and quotient
# steps; `whnf` adds delta unfolding and closed Nat arithmetic. Results are
# memoized in the value store's memo columns.

# Raised when a bounded probe runs out of steps; the probe answers false.
struct ProbeExhausted <: Exception end

@inline function tick!(e::ExportEnv)
    e.fuel -= 1
    e.fuel > 0 || outoffuel(e)
    nothing
end
function outoffuel(e::ExportEnv)
    e.probefuel >= 0 && throw(ProbeExhausted())
    decline("conversion step limit")
end

function whnfcore(e::ExportEnv, v::Value)::Value
    k = kind(e, v)
    k == KAPP && return appcore(e, v)
    k == KPROJ && return projcore(e, v)
    k == KDELAYED && return whnfcore(e, @force(e, v))
    v
end
function appcore(e::ExportEnv, v::Value)::Value
    known = getcore(e, v)
    isnone(known) || return known
    head = apphead(e, v)
    k = kind(e, head)
    step = if k == KCONST
        reducerec(e, head, v)
    elseif k == KPROJ
        f = projcore(e, head)
        f == head ? NONE : applyspine(e, f, v)
    else
        NONE
    end
    result = isnone(step) ? v : whnfcore(e, step)
    e.nomemo || setcore!(e, v, result)
    result
end
function projcore(e::ExportEnv, v::Value)::Value
    known = getcore(e, v)
    isnone(known) || return known
    field = reduceproj(e, projname(e, v), projindex(e, v), projsource(e, v))
    result = isnone(field) ? v : whnfcore(e, field)
    e.nomemo || setcore!(e, v, result)
    result
end
function reduceproj(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    s = whnf(e, source)
    isstring(e, s) && (s = whnf(e, expandstring(e, literal(e, s))))
    ctorfield(e, name, index, s)
end

@noinline function reducerec(e::ExportEnv, c::Value, v::Value)::Value
    name = constname(e, c)
    if name == e.quotlift || name == e.quotind
        return reducequot(e, v, name == e.quotlift ? 6 : 5)
    end
    r = get(e.recursors, name, nothing)
    isnothing(r) && return NONE
    iota(e, c, v, r)
end
# Quot.lift f h (Quot.mk r a) and Quot.ind h (Quot.mk r a) apply their
# fourth argument to `a`.
function reducequot(e::ExportEnv, v::Value, position::Int)::Value
    n = nargs(e, v)
    n >= position || return NONE
    mk = whnf(e, argument(e, v, position))
    isapp(e, mk) || return NONE
    head = apphead(e, mk)
    isconst(e, head) && constname(e, head) == e.quotmk && nargs(e, mk) == 3 || return NONE
    f = applyval(e, argument(e, v, 4), argument(e, mk, 3))
    n == position ? f : apply(e, f, INPOOL, Int(rec(e, v).b) + position + 1, Int(rec(e, v).b) + n)
end
function iota(e::ExportEnv, c::Value, v::Value, r::RecInfo)::Value
    prefix = r.nparams + r.nmotives + r.nminors
    major = prefix + r.nindices + 1
    nargs(e, v) >= major || return NONE
    m = argument(e, v, major)
    r.k && (m = ctorwhenk(e, r, m))
    m = majorview(e, r, whnfmajor(e, r, m))
    ctor = headval(e, m)
    isconst(e, ctor) || return NONE
    rule = get(r.rules, constname(e, ctor), nothing)
    isnothing(rule) && return NONE
    nargs(e, m) == rule.ctorparams + rule.nfields || return NONE
    rhs = rulevalue(e, c, constname(e, ctor), rule)
    isnone(rhs) && return NONE
    applyrule(e, rhs, v, prefix, major, m, rule.nfields)
end
function applyrule(e::ExportEnv, rhs::Value, v::Value, prefix::Int, major::Int, m::Value, nfields::Int)::Value
    base = e.stack.top
    args, fields = arguments(e, v), arguments(e, m)
    for x in view(args, 1:prefix)
        pushstack!(e, Val(:stack), x)
    end
    for x in view(fields, length(fields)-nfields+1:length(fields))
        pushstack!(e, Val(:stack), x)
    end
    for x in view(args, major+1:length(args))
        pushstack!(e, Val(:stack), x)
    end
    result = apply(e, rhs, ONSTACK, base + 1, e.stack.top)
    truncate!(e.stack, base)
    result
end
function rulevalue(e::ExportEnv, c::Value, ctor::Int32, rule::ComputationRule)::Value
    name, levels = constname(e, c), constlevels(e, c)
    key = RuleKey(name, ctor, levels)
    h = keyhash(key)
    known = getvalue(e, Val(:rules), key, h)
    isnone(known) || return known
    d = e.declarations[name]
    ps, us = declparams(e, d), levellist(e, levels)
    length(ps) == length(us) || return NONE
    putvalue!(e, Val(:rules), key, h, evaluate(e, rule.rhs, scope(e, d.paramsid, levels)))
end
# The major premise in weak head normal form. A structure's major premise may have none, but its eta
# expansion lets the rule fire without reducing it, so a bounded reduction that runs out is replaced by
# the expansion, which is definitionally equal.
function whnfmajor(e::ExportEnv, r::RecInfo, m::Value)::Value
    (e.probefuel >= 0 || length(r.rules) != 1) && return whnf(e, m)
    ctor = first(keys(r.rules))
    structlike(get(e.structures, e.constructors[ctor][1], nothing)) || return whnf(e, m)
    w = boundedwhnf(e, m)
    isnone(w) || return w
    expanded = structeta(e, ctor, m)
    expanded == m ? whnf(e, m) : expanded
end
# `whnf` within PROBE_BUDGET steps, or NONE when it runs out of them.
function boundedwhnf(e::ExportEnv, m::Value)::Value
    outer, depth = e.fuel, e.depth
    stack, exprs = length(e.stack), length(e.exprstack)
    budget = min(outer, PROBE_BUDGET)
    e.fuel, e.probefuel = budget, outer
    try
        whnf(e, m)
    catch err
        err isa ProbeExhausted || rethrow()
        truncate!(e.stack, stack)
        truncate!(e.exprstack, exprs)
        NONE
    finally
        e.fuel = outer - (budget - e.fuel)
        e.probefuel, e.depth = -1, depth
    end
end
# Literals and structure values become constructor applications.
function majorview(e::ExportEnv, r::RecInfo, m::Value)::Value
    isnat(e, m) && return natctor(e, m)
    isstring(e, m) && return whnf(e, expandstring(e, literal(e, m)))
    isctor(e, headval(e, m)) && return m
    length(r.rules) == 1 || return m
    structeta(e, first(keys(r.rules)), m)
end
isctor(e::ExportEnv, h::Value) = isconst(e, h) && haskey(e.constructors, constname(e, h))
function natctor(e::ExportEnv, m::Value)::Value
    _, z, s = e.nat
    n = natval(e, m)
    iszero(n) && return mkconst(e, z, Int32(1))
    applyval(e, mkconst(e, s, Int32(1)), mknat(e, n - 1))
end
# Expand a value of a non-recursive, unindexed single-constructor family into its constructor applied
# to projections. A proof is expanded only when the family eliminates into every sort.
function structeta(e::ExportEnv, ctor::Int32, m::Value)::Value
    family, np, nf = e.constructors[ctor]
    st = get(e.structures, family, nothing)
    isnothing(st) && return m
    (st.recursive || st.indexed) && return m
    ty = whnf(e, valuetype(e, m))
    isapp(e, ty) || isconst(e, ty) || return m
    head = headval(e, ty)
    isconst(e, head) && constname(e, head) == family || return m
    isprop(e, ty) && !st.proofeta && return m
    length(arguments(e, ty)) == np || return m
    args = collect(arguments(e, ty))
    for i = 0:nf-1
        push!(args, mkproj(e, family, Int32(i), m))
    end
    apply(e, mkconst(e, ctor, constlevels(e, head)), args)
end
# With K, a proof of an index-matching instance is the nullary constructor.
function ctorwhenk(e::ExportEnv, r::RecInfo, m::Value)::Value
    ctor = first(keys(r.rules))
    family, np, _ = e.constructors[ctor]
    ty = whnf(e, valuetype(e, m))
    head = headval(e, ty)
    isconst(e, head) && constname(e, head) == family || return m
    args = arguments(e, ty)
    params = collect(view(args, 1:min(np, length(args))))
    candidate = apply(e, mkconst(e, ctor, constlevels(e, head)), params)
    @defeq(e, ty, valuetype(e, candidate)) ? candidate : m
end

function whnf(e::ExportEnv, v::Value)::Value
    k = kind(e, v)
    k in (KAPP, KCONST, KPROJ) || return k == KDELAYED ? whnf(e, @force(e, v)) : v
    known = getwhnf(e, v)
    isnone(known) || return known
    base = length(e.stack)
    result = whnfloop(e, v)
    if !e.nomemo
        for i = base+1:length(e.stack)
            setwhnf!(e, e.stack[i], result)
        end
    end
    truncate!(e.stack, base)
    result
end
function whnfloop(e::ExportEnv, t::Value)::Value
    while true
        tick!(e)
        hasmemo(e, t) || return t
        known = getwhnf(e, t)
        isnone(known) || return known
        pushstack!(e, Val(:stack), t)
        core = whnfcore(e, t)
        n = reducenat(e, core)
        isnone(n) || return n
        next = unfold(e, core)
        isnone(next) && return core
        t = next
    end
end

# The delta height of the head constant, or -1 when it does not unfold.
# Constant core slots store height + 2, with -1 reserved for abbreviations
# and zero for a cache miss. Regular heights fit in a signed 32-bit integer.
function deltaheight(e::ExportEnv, v::Value)::Int
    head = headval(e, v)
    isconst(e, head) || return -1
    code = ordinal(getcore(e, head))
    code != 0 && return code == -1 ? typemax(Int) : Int(code - Int32(2))
    d = get(e.declarations, constname(e, head), nothing)
    isnothing(d) && return -1
    height = d.body == 0 || length(declparams(e, d)) != length(levellist(e, constlevels(e, head))) ? -1 : d.height
    if !e.nomemo && (height <= typemax(Int32) || height == typemax(Int))
        code = height == typemax(Int) ? Int32(-1) : (height % Int32) + Int32(2)
        setcore!(e, head, Value(code))
    end
    height
end
function unfold(e::ExportEnv, v::Value)::Value
    isapp(e, v) || isconst(e, v) || return NONE
    known = getunfolded(e, v)
    isnone(known) || return known == NOUNFOLD ? NONE : known
    head = headval(e, v)
    isconst(e, head) && deltaheight(e, head) >= 0 || return remember!(e, v, NOUNFOLD)
    f = delta(e, head)
    isapp(e, v) ? remember!(e, v, applyspine(e, f, v)) : f
end
function remember!(e::ExportEnv, v::Value, r::Value)::Value
    e.nomemo || setunfolded!(e, v, r)
    r == NOUNFOLD ? NONE : r
end
# The body of a canonical constant is its unfolding without arguments.
function delta(e::ExportEnv, c::Value)::Value
    known = getunfolded(e, c)
    (isnone(known) || known == NOUNFOLD) || return known
    name, levels = constname(e, c), constlevels(e, c)
    d = e.declarations[name]
    setunfolded!(e, c, evaluate(e, d.body, scope(e, d.paramsid, levels)))
end

# A natural number literal for a numeral value in weak head normal form.
function natvalue(e::ExportEnv, v::Value)::Union{Nothing,UInt64,BigInt}
    w = whnf(e, v)
    isnat(e, w) && return natval(e, w)
    isconst(e, w) && constname(e, w) == e.nat[2] && return UInt64(0)
    nothing
end
function reducenat(e::ExportEnv, v::Value)::Value
    isapp(e, v) || return NONE
    head = apphead(e, v)
    isconst(e, head) || return NONE
    n = nargs(e, v)
    name = constname(e, head)
    if n == 1 && name == e.nat[3]
        x = natvalue(e, argument(e, v, 1))
        return isnothing(x) ? NONE : mknat(e, natadd(x, UInt64(1)))
    end
    n == 2 || return NONE
    op = get(e.native, name, :none)
    op === :none && return NONE
    x = natvalue(e, argument(e, v, 1))
    isnothing(x) && return NONE
    y = natvalue(e, argument(e, v, 2))
    isnothing(y) ? NONE : computeop(e, op, x, y)
end
