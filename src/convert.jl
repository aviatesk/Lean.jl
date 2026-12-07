# Definitional equality. Interned values make most comparisons a handle
# test; settled pairs are remembered in a verdict table.

# Steps a same-head argument probe may take before both sides unfold.
const PROBE_BUDGET = 16384
# Nodes a structural comparison may visit before it gives up.
const SAME_FUEL = 512

@inline orderedpair(a::Value, b::Value)::Key = ordinal(a) < ordinal(b) ? PairKey(a, b) : PairKey(b, a)

@noinline function defeqdistinct(e::ExportEnv, t::Value, s::Value)::Bool
    key = orderedpair(t, s)
    h = keyhash(key)
    known = getflag(e, Val(:verdicts), key, h)
    known >= 0 && return known == 1
    tick!(e)
    e.samefuel = SAME_FUEL
    r = same(e, t, s) || defeqcore(e, t, s)
    keep = r || !islambda(e, t) && !islambda(e, s)
    keep && !e.nomemo && putflag!(e, Val(:verdicts), key, h, r)
    r
end
samelevels(e::ExportEnv, a::Int32, b::Int32) = a == b || unequallists(e, a, b)
@noinline unequallists(e::ExportEnv, a::Int32, b::Int32) = samelevels(e, levellist(e, a), levellist(e, b))
samelevels(e::ExportEnv, a::Vector{Int32}, b::Vector{Int32}) =
    length(a) == length(b) && all(i -> ueq(e.universes, a[i], b[i]), eachindex(a))
sameconst(e::ExportEnv, a::Rec, b::Rec) = a.a == b.a && samelevels(e, a.b, b.b)
# Level and literal comparisons that need tables run out of line.
@inline samelevel(e::ExportEnv, a::Int32, b::Int32) = a == b || levelsequal(e, a, b)
@noinline levelsequal(e::ExportEnv, a::Int32, b::Int32) = ueq(e.universes, a, b)
@noinline sameliteral(e::ExportEnv, a::Value, b::Value) = literal(e, a) == literal(e, b)
# Numerals of either representation with the same number.
@noinline samenat(e::ExportEnv, a::Value, b::Value) = isnat(e, a) && isnat(e, b) && natval(e, a) == natval(e, b)

# Bounded structural equality. False means unknown.
function same(e::ExportEnv, a::Value, b::Value)::Bool
    a == b && return true
    e.samefuel <= 0 && return false
    e.samefuel -= 1
    ra, rb = rec(e, a), rec(e, b)
    k = ra.kind
    k == rb.kind || return samenat(e, a, b)
    k == KAPP && return @samespine(e, ra, rb)
    k == KCONST && return sameconst(e, ra, rb)
    k == KSORT && return samelevel(e, ra.a, rb.a)
    k in (KNAT, KBIGNAT) && return samenat(e, a, b)
    k == KSTR && return sameliteral(e, a, b)
    k == KPROJ && return ra.a == rb.a && ra.b == rb.b && same(e, Value(ra.c), Value(rb.c))
    k == KBINDER && return @samebinder(e, ra, rb)
    k == KDELAYED && return ra.a == rb.a && ra.d == rb.d && sameenv(e, Env(ra.c), Env(rb.c))
    false
end
function sameenv(e::ExportEnv, a::Env, b::Env)::Bool
    while a != b
        !isempty(a) && !isempty(b) || return false
        ra, rb = envrec(e, a), envrec(e, b)
        ra.head == rb.head || same(e, ra.head, rb.head) || return false
        a, b = ra.tail, rb.tail
    end
    true
end

function defeqcore(e::ExportEnv, t::Value, s::Value)::Bool
    q = quick(e, t, s)
    q >= 0 && return q == 1
    sameheadprobe(e, t, s) && return true
    if !typeformer(e, t)
        p = proofirrelevant(e, t, s)
        p >= 0 && return p == 1
    end
    tn, sn = whnfcore(e, t), whnfcore(e, s)
    if tn != t || sn != s
        q = quick(e, tn, sn)
        q >= 0 && return q == 1
    end
    code, ts, ss = lazydelta(e, tn, sn)
    code == STUCK || return code == SETTLED_EQUAL
    defeqstuck(e, ts, ss)
end
# `lazydelta` passes forms already reduced by `whnfcore`.
function defeqstuck(e::ExportEnv, t::Value, s::Value)::Bool
    rt, rs = rec(e, t), rec(e, s)
    if rt.kind == KCONST && rs.kind == KCONST
        sameconst(e, rt, rs) && return true
    elseif rt.kind == KPROJ && rs.kind == KPROJ
        rt.a == rs.a && rt.b == rs.b && @defeq(e, Value(rt.c), Value(rs.c)) && return true
    end
    (@defeqapp(e, t, s) || eta(e, t, s) || eta(e, s, t) || etastruct(e, t, s) || etastruct(e, s, t)) && return true
    r = stringexpand(e, t, s)
    r >= 0 && return r == 1
    unitlike(e, t, s)
end
# Answers of the partial tests below: -1 for unknown, else 0 or 1.
answer(r::Bool)::Int = Int(r)
function quick(e::ExportEnv, t::Value, s::Value)::Int
    t == s && return 1
    isdelayed(e, t) && return quick(e, @force(e, t), s)
    isdelayed(e, s) && return quick(e, t, @force(e, s))
    rt, rs = rec(e, t), rec(e, s)
    k = rt.kind
    k == KBINDER && rs.kind == KBINDER && rt.pi == rs.pi && return answer(defeqbinder(e, t, s))
    k == rs.kind || return isnat(e, t) && isnat(e, s) ? answer(samenat(e, t, s)) : -1
    k == KSORT && return answer(samelevel(e, rt.a, rs.a))
    k in (KNAT, KBIGNAT) && return answer(samenat(e, t, s))
    k == KSTR && return answer(sameliteral(e, t, s))
    -1
end
function defeqbinder(e::ExportEnv, t::Value, s::Value)::Bool
    depth = e.depth
    r = defeqbinders(e, t, s)
    e.depth = depth
    r
end
function defeqbinders(e::ExportEnv, t::Value, s::Value)::Bool
    while isbinder(e, t) && isbinder(e, s) && rec(e, t).pi == rec(e, s).pi
        rt, rs = rec(e, t), rec(e, s)
        td, sd = @force(e, Value(rt.b)), @force(e, Value(rs.b))
        td == sd || @defeq(e, td, sd) || return false
        rt.a == rs.a && rt.typed == rs.typed && rt.d == rs.d && rt.c == rs.c && return true
        reads = readszero(e.nodes[rt.a]) || readszero(e.nodes[rs.a])
        x = reads ? binderlocal(e, sd) : UNUSED
        e.depth += 1
        t, s = enter(e, t, x), enter(e, s, x)
    end
    @defeq(e, t, s)
end

# Whether the head's declared type shows `v` is a type, hence not a proof.
function typeformer(e::ExportEnv, v::Value)::Bool
    k = kind(e, v)
    k in (KSORT, KNAT, KBIGNAT, KSTR) && return true
    k == KBINDER && return rec(e, v).pi
    head = headval(e, v)
    isconst(e, head) || return false
    d = get(e.declarations, constname(e, head), nothing)
    isnothing(d) && return false
    id = d.ty
    for _ = 1:(k == KAPP ? nargs(e, v) : 0)
        n = e.nodes[id]
        n.tag == Pi || return false
        id = n.b
    end
    # A term whose type is any sort, including Prop itself, is not a proof.
    e.nodes[id].tag == SortTerm || positivetype(e, id)
end
# Whether the type expression `id` applies a constant whose result is a sort above Prop, so its terms are data.
function positivetype(e::ExportEnv, id::Int32)::Bool
    k = 0
    n = e.nodes[id]
    while n.tag == App
        k += 1
        n = e.nodes[n.a]
    end
    n.tag == ConstTerm && positivesort(e, n.a, k)
end
# Whether `k` arguments to the constant `name` leave a sort above Prop.
function positivesort(e::ExportEnv, name::Int32, k::Int)::Bool
    d = get(e.declarations, name, nothing)
    isnothing(d) && return false
    ty = d.ty
    for _ = 1:k
        m = e.nodes[ty]
        m.tag == Pi || return false
        ty = m.b
    end
    m = e.nodes[ty]
    m.tag == SortTerm && positivelevel(e, m.a)
end
function positivelevel(e::ExportEnv, id::Int32)::Bool
    n = e.universes.nodes[id]
    n.tag == LSucc || (n.tag == LMax && (positivelevel(e, n.a) || positivelevel(e, n.b))) ||
        (n.tag == LIMax && positivelevel(e, n.b))
end
function proofirrelevant(e::ExportEnv, t::Value, s::Value)::Int
    tt = valuetype(e, t)
    isprop(e, tt) || return -1
    answer(@defeq(e, tt, valuetype(e, s)))
end

# Applications of one unfoldable constant are equal when their arguments
# are; a bounded probe tries that before unfolding.
function sameheadprobe(e::ExportEnv, t::Value, s::Value)::Bool
    isapp(e, t) && isapp(e, s) || return false
    nargs(e, t) == nargs(e, s) || return false
    th, sh = apphead(e, t), apphead(e, s)
    isconst(e, th) && isconst(e, sh) || return false
    constname(e, th) == constname(e, sh) || return false
    deltaheight(e, th) >= 0 && samelevels(e, constlevels(e, th), constlevels(e, sh)) || return false
    probeargs(e, t, s)
end
function probeargs(e::ExportEnv, t::Value, s::Value)::Bool
    key = orderedpair(t, s)
    h = keyhash(key)
    getflag(e, Val(:failures), key, h) >= 0 && return false
    e.probefuel >= 0 && return @argseq(e, t, s)
    r = probe(e, t, s)
    r || e.nomemo || putflag!(e, Val(:failures), key, h, true)
    r
end
function probe(e::ExportEnv, t::Value, s::Value)::Bool
    outer, depth = e.fuel, e.depth
    stack, exprs = length(e.stack), length(e.exprstack)
    budget = min(outer, PROBE_BUDGET)
    e.fuel, e.probefuel = budget, outer
    r = try
        @argseq(e, t, s)
    catch err
        err isa ProbeExhausted || rethrow()
        truncate!(e.stack, stack)
        truncate!(e.exprstack, exprs)
        false
    finally
        e.fuel = outer - (budget - e.fuel)
        e.probefuel, e.depth = -1, depth
    end
    r
end
# Only the first arguments can be skipped; the mask is stored shifted left beside a presence bit.
const IRRELEVANT_LIMIT = 63
# Bit i-1 marks argument i of the application `t` as irrelevant to equality of applications
# of its head constant: a proof, or an argument that the unfolded body never reads.
function irrelevantargs(e::ExportEnv, t::Value)::UInt64
    head = apphead(e, t)
    isconst(e, head) || return UInt64(0)
    name, count = constname(e, head), nargs(e, t)
    key = nodeword(name, Int32(count))
    h = scopehash(key)
    known = memoget(e.irrelevant, key, h)
    iszero(known) || return known >> 1
    mask = computeirrelevant(e, name, count)
    memoput!(e.irrelevant, key, h, mask << 1 | UInt64(1)) && grow!(e.irrelevant)
    mask
end
function computeirrelevant(e::ExportEnv, name::Int32, count::Int)::UInt64
    d = get(e.declarations, name, nothing)
    isnothing(d) && return UInt64(0)
    proofs, reads = proofargs(e, d, count)
    unread = unreadargs(e, name, d, count)
    (unread & ~comparedargs(proofs, unread, reads)) | proofs
end
# Arguments that must still be compared so that the proofs skipped for their type have equal types: those the
# domain of such a proof reads. A proof that is itself needed passes the requirement on to its own domain.
function comparedargs(proofs::UInt64, unread::UInt64, reads::Vector{UInt64})::UInt64
    need = UInt64(0)
    for i = length(reads)-1:-1:0
        bit = UInt64(1) << i
        iszero(proofs & bit) && continue
        (iszero(unread & bit) || !iszero(need & bit)) && (need |= reads[i+1])
    end
    need
end
# Arguments bound by the leading lambdas of the body that no later subterm reads.
function unreadargs(e::ExportEnv, name::Int32, d::Declaration, count::Int)::UInt64
    d.body == 0 && return UInt64(0)
    (haskey(e.native, name) || haskey(e.intnative, name)) && return UInt64(0)
    id, bound = d.body, 0
    while bound < min(count, IRRELEVANT_LIMIT) && e.nodes[id].tag == Lam
        id, bound = e.nodes[id].b, bound + 1
    end
    f = e.facts[id]
    f.support > 64 && return UInt64(0)
    skip = UInt64(0)
    for i = 0:bound-1
        iszero((f.mask >> (bound - 1 - i)) & 1) && (skip |= UInt64(1) << i)
    end
    skip
end
# Arguments whose declared domain is a proposition, and for each argument the earlier ones its domain reads.
function proofargs(e::ExportEnv, d::Declaration, count::Int)::Tuple{UInt64,Vector{UInt64}}
    id, skip = d.ty, UInt64(0)
    doms, reads = Int32[], UInt64[]
    for i = 0:min(count, IRRELEVANT_LIMIT)-1
        n = e.nodes[id]
        n.tag == Pi || break
        propdomain(e, n.a, doms) && (skip |= UInt64(1) << i)
        push!(reads, bitreverse(e.facts[n.a].mask) >> (64 - i))
        push!(doms, n.a)
        id = n.b
    end
    skip, reads
end
# Whether the type expression `id` is syntactically a proposition. `doms` holds the enclosing binder domains.
function propdomain(e::ExportEnv, id::Int32, doms::Vector{Int32})::Bool
    mark = length(doms)
    n = e.nodes[id]
    while n.tag == Pi
        push!(doms, n.a)
        id = n.b
        n = e.nodes[id]
    end
    k = 0
    while n.tag == App
        k += 1
        n = e.nodes[n.a]
    end
    r = propresult(e, n, k, doms)
    resize!(doms, mark)
    r
end
# Whether applying the head `n` to `k` arguments yields a sort that is zero.
function propresult(e::ExportEnv, n::Node, k::Int, doms::Vector{Int32})::Bool
    ty = Int32(0)
    if n.tag == ConstTerm
        d = get(e.declarations, n.a, nothing)
        isnothing(d) || (ty = d.ty)
    elseif n.tag == Bound && n.a < length(doms)
        ty = doms[length(doms)-n.a]
    end
    for _ = 1:k
        ty == 0 && return false
        m = e.nodes[ty]
        ty = m.tag == Pi ? m.b : Int32(0)
    end
    ty != 0 && e.nodes[ty].tag == SortTerm && zerolevel(e, e.nodes[ty].a)
end
function zerolevel(e::ExportEnv, id::Int32)::Bool
    n = e.universes.nodes[id]
    n.tag == LZero || (n.tag == LMax && zerolevel(e, n.a) && zerolevel(e, n.b)) || (n.tag == LIMax && zerolevel(e, n.b))
end

function natpred(e::ExportEnv, v::Value, r::Rec)::Value
    if r.kind in (KNAT, KBIGNAT)
        n = natval(e, v)
        return iszero(n) ? NONE : mknat(e, n - 1)
    end
    r.kind == KAPP && r.c == 1 || return NONE
    head = rec(e, Value(r.a))
    head.kind == KCONST && head.a == e.nat[3] ? (@inbounds e.store.args[r.b+1]) : NONE
end
iszeronat(e::ExportEnv, v::Value, r::Rec) =
    r.kind in (KNAT, KBIGNAT) ? iszero(natval(e, v)) :
    r.kind == KCONST && r.a == e.nat[2] && e.nat[2] != 0
function offset(e::ExportEnv, t::Value, s::Value)::Int
    first(e.nat) == 0 && return -1
    rt = rec(e, t)
    iszeronat(e, t, rt) && iszeronat(e, s, rec(e, s)) && return 1
    a = natpred(e, t, rt)
    isnone(a) && return -1
    b = natpred(e, s, rec(e, s))
    isnone(b) ? -1 : answer(@defeq(e, a, b))
end
# Outcomes of `lazydelta`: settled either way, or stuck at a pair without
# delta steps.
const SETTLED_DIFFERENT = Int8(0)
const SETTLED_EQUAL = Int8(1)
const STUCK = Int8(2)
settled(r::Int, t::Value, s::Value)::Tuple{Int8,Value,Value} = (r == 1 ? SETTLED_EQUAL : SETTLED_DIFFERENT, t, s)
# Abbreviations are cheap to unfold and need not be remembered.
pastform(v::Value, h::Int, previous::Value) = h == typemax(Int) ? previous : v
function lazydelta(e::ExportEnv, t::Value, s::Value)::Tuple{Int8,Value,Value}
    pt, ps = NONE, NONE
    while true
        r = @deltaarithmetic(e, t, s)
        r >= 0 && return settled(r, t, s)
        ht, hs = deltaheight(e, t), deltaheight(e, s)
        @metpast(e, t, s, pt, ps) && return (SETTLED_EQUAL, t, s)
        ht < 0 && hs < 0 && return (STUCK, t, s)
        if ht > hs
            pt, t = pastform(t, ht, pt), @unfoldcore(e, t)
        elseif hs > ht
            ps, s = pastform(s, hs, ps), @unfoldcore(e, s)
        else
            sameheadprobe(e, t, s) && return (SETTLED_EQUAL, t, s)
            t, s = @unfoldcore(e, t), @unfoldcore(e, s)
        end
        q = quick(e, t, s)
        q >= 0 && return settled(q, t, s)
    end
end
function closednat(e::ExportEnv, t::Value, s::Value)::Int
    (isopen(e, t) || isopen(e, s)) && return -1
    tv = reducenat(e, t)
    isnone(tv) || return answer(defeqcore(e, tv, s))
    sv = reducenat(e, s)
    isnone(sv) ? -1 : answer(defeqcore(e, t, sv))
end

function eta(e::ExportEnv, t::Value, s::Value)::Bool
    islambda(e, t) || return false
    islambda(e, s) && return false
    p = whnf(e, valuetype(e, s))
    ispi(e, p) || return false
    td = @force(e, binderdom(e, t))
    pd = binderdom(e, p)
    td == pd || @defeq(e, td, pd) || return false
    depth = e.depth
    x = binderlocal(e, pd)
    e.depth += 1
    r = @defeq(e, enter(e, t, x), applyval(e, s, x))
    e.depth = depth
    r
end
structlike(st::Union{Nothing,StructInfo}) = !isnothing(st) && !st.indexed && !st.recursive
function etastruct(e::ExportEnv, t::Value, s::Value)::Bool
    isapp(e, s) || return false
    head = apphead(e, s)
    isconst(e, head) || return false
    info = get(e.constructors, constname(e, head), nothing)
    isnothing(info) && return false
    family, np, nf = info
    structlike(get(e.structures, family, nothing)) && nargs(e, s) == np + nf || return false
    @defeq(e, valuetype(e, t), valuetype(e, s)) || return false
    for i = 1:nf
        @defeq(e, mkproj(e, family, Int32(i - 1), t), argument(e, s, np + i)) || return false
    end
    true
end
function stringexpand(e::ExportEnv, t::Value, s::Value)::Int
    isstring(e, t) && !isstring(e, s) && return answer(defeqcore(e, expandstring(e, literal(e, t)), s))
    isstring(e, s) && !isstring(e, t) && return answer(defeqcore(e, t, expandstring(e, literal(e, s))))
    -1
end
# Values of a structure type without fields are all equal.
function unitlike(e::ExportEnv, t::Value, s::Value)::Bool
    tt = whnf(e, valuetype(e, t))
    head = headval(e, tt)
    isconst(e, head) || return false
    st = get(e.structures, constname(e, head), nothing)
    structlike(st) && st.nfields == 0 || return false
    @defeq(e, tt, valuetype(e, s))
end
compareval(e::ExportEnv, a::Value, b::Value, _ = 0) = @defeq(e, a, b)
