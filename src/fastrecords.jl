# Match the compact records produced by lean4export in place. Each matcher
# takes the buffer address and a one-based record offset. It returns the
# offset after the newline, or zero when the layout or references require
# the general reader, which also reports malformed records.

# A literal of at most 32 bytes, compared a word at a time. The words after the
# literal's end are masked, so the buffer must be readable that far.
struct Token
    words::NTuple{4,UInt64}
    masks::NTuple{4,UInt64}
    len::Int
end
function Token(text::String)
    n = sizeof(text)
    n <= 32 || throw(ArgumentError("token longer than 32 bytes"))
    byte(j, full) = j <= n ? full : zero(full)
    word(k) = foldr((j, w) -> (w << 8) | byte(j, UInt64(codeunit(text, min(j, n)))), 8k-7:8k; init = UInt64(0))
    mask(k) = foldr((j, w) -> (w << 8) | byte(j, UInt64(0xff)), 8k-7:8k; init = UInt64(0))
    Token(ntuple(word, 4), ntuple(mask, 4), n)
end

@inline load64(q::Ptr{UInt8}) = unsafe_load(Ptr{UInt64}(q))
@inline byteat(base::Ptr{UInt8}, p::Int) = unsafe_load(base + (p - 1))

# Whether token `t` occurs at offset `p`.
@inline function hastoken(base::Ptr{UInt8}, p::Int, t::Token)::Bool
    q = base + (p - 1)
    d = (load64(q) ⊻ t.words[1]) & t.masks[1]
    d |= (load64(q + 8) ⊻ t.words[2]) & t.masks[2]
    d |= (load64(q + 16) ⊻ t.words[3]) & t.masks[3]
    d |= (load64(q + 24) ⊻ t.words[4]) & t.masks[4]
    d == 0
end

# The number of ASCII digits starting the little-endian word. A carry out of
# a byte only reaches later bytes, after the first non-digit.
@inline function leadingdigits(word::UInt64)::Int
    x = word ⊻ 0x3030303030303030
    nondigit = (x | (x + 0x0606060606060606)) & 0xf0f0f0f0f0f0f0f0
    trailing_zeros(nondigit) >> 3
end
# The value of eight decimal digits, one per byte, most significant first.
@inline function swardigits(digits::UInt64)::Int
    pairs = (digits * UInt64(10) + (digits >> 8)) & 0x00ff00ff00ff00ff
    quads = (pairs * UInt64(100) + (pairs >> 16)) & 0x0000ffff0000ffff
    Int((quads & 0xffff) * UInt64(10000) + (quads >> 32))
end
const DIGIT_BITS = 0x0f0f0f0f0f0f0f0f

# The decimal index at offset `p` and the offset after it, which is zero when
# no valid index below typemax(Int32) starts there (JSON allows no leading zeros).
@inline function index(base::Ptr{UInt8}, p::Int)::Tuple{Int,Int}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    n == 0 && return (0, 0)
    n > 1 && (w & 0xff) == 0x30 && return (0, 0)
    n < 8 && return (swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    longindex(base, p + 8, swardigits(w & DIGIT_BITS))
end
# Nine or ten digits: the eight digits before `p` have value `x`.
@inline function longindex(base::Ptr{UInt8}, p::Int, x::Int)::Tuple{Int,Int}
    d = Int(byteat(base, p)) - 48
    0 <= d <= 9 || return (x, p)
    x = 10x + d
    d = Int(byteat(base, p + 1)) - 48
    0 <= d <= 9 || return (x, p + 1)
    x = 10x + d
    d = Int(byteat(base, p + 2)) - 48
    0 <= d <= 9 || return x < typemax(Int32) ? (x, p + 2) : (0, 0)
    (0, 0)
end

const POWERS10 = (10, 100, 1000, 10_000, 100_000, 1_000_000, 10_000_000)
# A decimal value of at most eighteen digits and the offset after it, or
# (0, 0). Name components may exceed the Int32 range of export IDs.
@inline function wideindex(base::Ptr{UInt8}, p::Int)::Tuple{Int,Int}
    w = load64(base + (p - 1))
    leadingdigits(w) < 8 && return index(base, p)
    (w & 0xff) == 0x30 && return (0, 0)
    widetail(base, p + 8, swardigits(w & DIGIT_BITS))
end
# Up to ten more digits follow the eight digits of value `x` before `p`.
@inline function widetail(base::Ptr{UInt8}, p::Int, x::Int)::Tuple{Int,Int}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    n == 0 && return (x, p)
    n < 8 && return (x * POWERS10[n] + swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    x = x * 100_000_000 + swardigits(w & DIGIT_BITS)
    d = Int(byteat(base, p + 8)) - 48
    0 <= d <= 9 || return (x, p + 8)
    x = 10x + d
    d = Int(byteat(base, p + 9)) - 48
    0 <= d <= 9 || return (x, p + 9)
    byteat(base, p + 10) - 0x30 <= 0x09 ? (0, 0) : (10x + d, p + 10)
end

# Four zero-padded decimal digits packed in input byte order.
const DECIMAL4 = let table = Memory{UInt32}(undef, 10000)
    for x = 0:9999
        a, b = divrem(x, 100)
        c, d = divrem(a, 10)
        e, f = divrem(b, 10)
        table[x+1] = UInt32(c + 48) | (UInt32(d + 48) << 8) | (UInt32(e + 48) << 16) | (UInt32(f + 48) << 24)
    end
    table
end

const T_APP = Token("{\"app\":{\"arg\":")
const T_FN = Token(",\"fn\":")
const T_IE = Token("},\"ie\":")
const T_END1 = Token("}\n")
const T_END2 = Token("}}\n")
const T_LAM = Token(",\"lam\":{\"binderInfo\":\"")
const T_FORALL = Token("{\"forallE\":{\"binderInfo\":\"")
const T_DEFAULT = Token("default\",\"body\":")
const T_IMPLICIT = Token("implicit\",\"body\":")
const T_INST_IMPLICIT = Token("instImplicit\",\"body\":")
const T_STRICT_IMPLICIT = Token("strictImplicit\",\"body\":")
const T_NAME = Token(",\"name\":")
const T_LETE = Token(",\"letE\":{\"body\":")
const T_NONDEP_FALSE = Token(",\"nondep\":false,\"type\":")
const T_NONDEP_TRUE = Token(",\"nondep\":true,\"type\":")
const T_PROJ = Token(",\"proj\":{\"idx\":")
const T_STRUCT = Token(",\"struct\":")
const T_TYPENAME = Token(",\"typeName\":")
const T_IL = Token("{\"il\":")
const T_SUCC = Token(",\"succ\":")
const T_MAX = Token(",\"max\":[")
const T_IMAX = Token(",\"imax\":[")
const T_PARAM = Token(",\"param\":")
const T_PAIR_END = Token("]}\n")
const T_TYPE = Token(",\"type\":")
const T_IN = Token("{\"in\":")
const T_STR_PRE = Token(",\"str\":{\"pre\":")
const T_STR_KEY = Token(",\"str\":\"")
const T_STR_END = Token("\"}}\n")
const T_NUM_I = Token(",\"num\":{\"i\":")
const T_PRE = Token(",\"pre\":")
const T_IE_OPEN = Token("{\"ie\":")
const T_SORT = Token(",\"sort\":")
const T_BVAR = Token("{\"bvar\":")
const T_IE_KEY = Token(",\"ie\":")
const T_CONST = Token("{\"const\":{\"name\":")
const T_US = Token(",\"us\":[")

# Match a known seven- or eight-digit expression ID and the record terminator.
@inline function predictapp(base::Ptr{UInt8}, p::Int, id::Int)::Int
    hi, lo = divrem(id, 10000)
    digits = UInt64(@inbounds DECIMAL4[hi+1]) | (UInt64(@inbounds DECIMAL4[lo+1]) << 32)
    if id < 10_000_000
        (load64(base + p - 1) & 0x00ffffffffffffff) == digits >> 8 || return 0
        return hastoken(base, p + 7, T_END1) ? p + 9 : 0
    end
    load64(base + p - 1) == digits && hastoken(base, p + 8, T_END1) ? p + 10 : 0
end

# Positions are valid references to existing, densely numbered objects.
@inline densename(e::ExportEnv, x::Int) = e.nameids.firstgap == typemax(Int32) && x < length(e.names)
@inline denselevel(e::ExportEnv, x::Int) = e.levelids.firstgap == typemax(Int32) && x < length(e.levels)
# A new expression numbered `id` is the next dense one.
@inline nextnode(e::ExportEnv, id::Int) = e.termids.firstgap == typemax(Int32) && id == length(e.nodes)

# Return zero for a missing raw ID; the general reader reports its exact error.
@inline function compactref(items, ids, raw::Int)::Int32
    if raw < ids.firstgap
        return raw < length(items) ? Int32(raw + 1) : Int32(0)
    end
    get(ids.sparse, Int32(raw), Int32(0))
end
@inline function compactnewnode(e::ExportEnv, id::Int)::Bool
    ids = e.termids
    gap = ids.firstgap
    gap == typemax(Int32) && return id >= length(e.nodes)
    id >= gap && !haskey(ids.sparse, Int32(id))
end

@noinline function sparsebinder!(e::ExportEnv, tag::TermTag, id::Int, name::Int, type::Int, body::Int)::Bool
    compactnewnode(e, id) || return false
    compactref(e.names, e.nameids, name) != 0 || return false
    dom = compactref(e.nodes, e.termids, type)
    bod = compactref(e.nodes, e.termids, body)
    dom != 0 && bod != 0 || return false
    addnode!(e, id, Node(tag, dom, bod))
    true
end
@noinline function sparseconst!(e::ExportEnv, id::Int, name::Int)::Bool
    compactnewnode(e, id) || return false
    i = compactref(e.names, e.nameids, name)
    i != 0 || return false
    addnode!(e, id, Node(ConstTerm, e.names[i], levelsid(e, e.levelbuf)))
    true
end

# Resolve sparse export IDs without changing the environment on a miss.
@noinline function pushsparseapp!(e::ExportEnv, id::Int, fn::Int, arg::Int)::Bool
    ids = e.termids
    count = length(e.nodes)
    gap = ids.firstgap == typemax(Int32) ? count : Int(ids.firstgap)
    id >= gap && !haskey(ids.sparse, Int32(id)) || return false
    f = fn < gap ? Int32(fn + 1) : get(ids.sparse, Int32(fn), Int32(0))
    a = arg < gap ? Int32(arg + 1) : get(ids.sparse, Int32(arg), Int32(0))
    f != 0 && a != 0 || return false
    ids.firstgap = Int32(gap)
    ids.sparse[Int32(id)] = Int32(count + 1)
    facts = applicationfacts!(e, f, a)
    push!(e.nodes, withflags(applicationnode(e, f, a), facts))
    true
end

@inline function pushapp!(e::ExportEnv, id::Int, fn::Int, arg::Int)::Bool
    nextnode(e, id) && fn < id && arg < id || return pushsparseapp!(e, id, fn, arg)
    pushdenseapp!(e, fn, arg)
    true
end

# Both operands precede the next dense ID. Their cached flags combine in the
# same way as the corresponding expression facts.
@inline function pushdenseapp!(e::ExportEnv, fn::Int, arg::Int)
    f, a = Int32(fn + 1), Int32(arg + 1)
    fnode, anode = @inbounds e.nodes[f], e.nodes[a]
    ff, af = @inbounds e.facts[f], e.facts[a]
    facts = ExprFacts(ff.mask | af.mask, max(ff.support, af.support), ff.leveldependent | af.leveldependent)
    spine = min(shortspinelength(fnode) + 0x01, SPINE_LIMIT)
    closed = fnode.flags & anode.flags & CLOSED
    depends = (fnode.flags | anode.flags) & (LEVELDEP | READSZERO)
    bound = anode.tag == Bound ? anode.a + Int32(1) : Int32(0)
    push!(e.facts, facts)
    push!(e.nodes, Node(App, (spine << 3) | closed | depends, f, a, bound))
    nothing
end
@inline function fastapp!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_APP) || return 0
    arg, i = index(base, p + T_APP.len)
    i != 0 && hastoken(base, i, T_FN) || return 0
    fn, i = index(base, i + T_FN.len)
    i != 0 && hastoken(base, i, T_IE) || return 0
    start = i + T_IE.len
    id = length(e.nodes)
    if 1_000_000 <= id < 100_000_000 && e.termids.firstgap == typemax(Int32) && fn < id && arg < id
        j = predictapp(base, start, id)
        if j != 0
            pushdenseapp!(e, fn, arg)
            return j
        end
    end
    id, i = index(base, start)
    i != 0 && hastoken(base, i, T_END1) || return 0
    pushapp!(e, id, fn, arg) ? i + T_END1.len : 0
end

# The offset after `<binderInfo>","body":`, or zero.
@inline function binderkind(base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_DEFAULT) && return p + T_DEFAULT.len
    hastoken(base, p, T_IMPLICIT) && return p + T_IMPLICIT.len
    hastoken(base, p, T_INST_IMPLICIT) && return p + T_INST_IMPLICIT.len
    hastoken(base, p, T_STRICT_IMPLICIT) && return p + T_STRICT_IMPLICIT.len
    0
end
# Match `<binderInfo>","body":B,"name":N,"type":T` and return (B, N, T, offset after).
@inline function binderfields(base::Ptr{UInt8}, p::Int)::NTuple{4,Int}
    i = binderkind(base, p)
    i == 0 && return (0, 0, 0, 0)
    body, i = index(base, i)
    i != 0 && hastoken(base, i, T_NAME) || return (0, 0, 0, 0)
    name, i = index(base, i + T_NAME.len)
    i != 0 && hastoken(base, i, T_TYPE) || return (0, 0, 0, 0)
    type, i = index(base, i + T_TYPE.len)
    (body, name, type, i)
end
@inline function pushbinder!(e::ExportEnv, tag::TermTag, id::Int, name::Int, type::Int, body::Int)::Bool
    nextnode(e, id) && type < id && body < id && densename(e, name) ||
        return sparsebinder!(e, tag, id, name, type, body)
    dom, bod = Int32(type + 1), Int32(body + 1)
    d, b = e.facts[dom], e.facts[bod]
    facts = ExprFacts(
        d.mask | underbinder(b), max(d.support, b.support - Int32(1)), d.leveldependent | b.leveldependent)
    push!(e.facts, facts)
    push!(e.nodes, withflags(Node(tag, dom, bod), facts))
    true
end
# `{"forallE":{...},"ie":I}` from its first byte.
@inline function fastforall!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_FORALL) || return 0
    body, name, type, i = binderfields(base, p + T_FORALL.len)
    i != 0 && hastoken(base, i, T_IE) || return 0
    id, i = index(base, i + T_IE.len)
    i != 0 && hastoken(base, i, T_END1) || return 0
    pushbinder!(e, Pi, id, name, type, body) ? i + T_END1.len : 0
end
# The rest of `{"ie":I,"lam":{...}}` after the index.
@inline function fastlam!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    hastoken(base, i, T_LAM) || return 0
    body, name, type, j = binderfields(base, i + T_LAM.len)
    j != 0 && hastoken(base, j, T_END2) || return 0
    pushbinder!(e, Lam, id, name, type, body) ? j + T_END2.len : 0
end
# The rest of `{"ie":I,"sort":L}` after the index.
@inline function fastsort!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    hastoken(base, i, T_SORT) || return 0
    level, j = index(base, i + T_SORT.len)
    j != 0 && hastoken(base, j, T_END1) || return 0
    nextnode(e, id) && denselevel(e, level) || return 0
    addnode!(e, id, Node(SortTerm, e.levels[level+1]))
    j + T_END1.len
end
# The rest of `{"ie":I,"letE":{...}}` after the index.
@inline function fastlet!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    hastoken(base, i, T_LETE) || return 0
    body, name, type, value, j = letfields(base, i + T_LETE.len)
    j != 0 && hastoken(base, j, T_END2) || return 0
    nextnode(e, id) && body < id && type < id && value < id && densename(e, name) || return 0
    addnode!(e, id, Node(LetTerm, Int32(type + 1), Int32(value + 1), Int32(body + 1)))
    j + T_END2.len
end
# Match `B,"name":N,"nondep":false,"type":T,"value":V` and return its values and the offset after.
@inline function letfields(base::Ptr{UInt8}, p::Int)::NTuple{5,Int}
    body, i = index(base, p)
    i != 0 && hastoken(base, i, T_NAME) || return (0, 0, 0, 0, 0)
    name, i = index(base, i + T_NAME.len)
    i != 0 || return (0, 0, 0, 0, 0)
    i =
        hastoken(base, i, T_NONDEP_FALSE) ? i + T_NONDEP_FALSE.len :
        hastoken(base, i, T_NONDEP_TRUE) ? i + T_NONDEP_TRUE.len : 0
    i != 0 || return (0, 0, 0, 0, 0)
    type, i = index(base, i)
    i != 0 && hastoken(base, i, T_VALUE) || return (0, 0, 0, 0, 0)
    value, i = index(base, i + T_VALUE.len)
    (body, name, type, value, i)
end
# The rest of `{"ie":I,"proj":{"idx":N,"struct":S,"typeName":T}}` after the index.
@inline function fastproj!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    hastoken(base, i, T_PROJ) || return 0
    idx, j = index(base, i + T_PROJ.len)
    j != 0 && hastoken(base, j, T_STRUCT) || return 0
    source, j = index(base, j + T_STRUCT.len)
    j != 0 && hastoken(base, j, T_TYPENAME) || return 0
    typename, j = index(base, j + T_TYPENAME.len)
    j != 0 && hastoken(base, j, T_END2) || return 0
    nextnode(e, id) && source < id && densename(e, typename) || return 0
    addnode!(e, id, Node(Proj, e.names[typename+1], Int32(idx), Int32(source + 1)))
    j + T_END2.len
end
@inline function fastie!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_IE_OPEN) || return 0
    id, i = index(base, p + T_IE_OPEN.len)
    i == 0 && return 0
    c = byteat(base, i + 2)
    c == UInt8('l') && return byteat(base, i + 3) == UInt8('a') ? fastlam!(e, base, i, id) : fastlet!(e, base, i, id)
    c == UInt8('p') && return fastproj!(e, base, i, id)
    fastsort!(e, base, i, id)
end

# Level records append the next dense level. Each one resolves its operands
# through dense references only; anything else uses the general reader.
@inline function fastsucc!(e::ExportEnv, base::Ptr{UInt8}, i::Int)::Int
    hastoken(base, i, T_SUCC) || return 0
    a, j = index(base, i + T_SUCC.len)
    j != 0 && hastoken(base, j, T_END1) && denselevel(e, a) || return 0
    push!(e.levels, universe!(e.universes, LSucc, e.levels[a+1]))
    j + T_END1.len
end
@inline function fastpair!(e::ExportEnv, base::Ptr{UInt8}, i::Int, tag::LevelTag, open::Token)::Int
    hastoken(base, i, open) || return 0
    a, j = index(base, i + open.len)
    j != 0 && byteat(base, j) == UInt8(',') || return 0
    b, j = index(base, j + 1)
    j != 0 && hastoken(base, j, T_PAIR_END) && denselevel(e, a) && denselevel(e, b) || return 0
    push!(e.levels, universe!(e.universes, tag, e.levels[a+1], e.levels[b+1]))
    j + T_PAIR_END.len
end
@inline function fastparam!(e::ExportEnv, base::Ptr{UInt8}, i::Int)::Int
    hastoken(base, i, T_PARAM) || return 0
    n, j = index(base, i + T_PARAM.len)
    j != 0 && hastoken(base, j, T_END1) && densename(e, n) || return 0
    push!(e.levels, universe!(e.universes, LParam, e.names[n+1]))
    j + T_END1.len
end
@inline function fastlevel!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_IL) || return 0
    id, i = index(base, p + T_IL.len)
    i != 0 && e.levelids.firstgap == typemax(Int32) && id == length(e.levels) || return 0
    c = byteat(base, i + 2)
    c == UInt8('s') && return fastsucc!(e, base, i)
    c == UInt8('p') && return fastparam!(e, base, i)
    c == UInt8('m') && return fastpair!(e, base, i, LMax, T_MAX)
    fastpair!(e, base, i, LIMax, T_IMAX)
end

@inline function fastbvar!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_BVAR) || return 0
    n, i = index(base, p + T_BVAR.len)
    i != 0 && hastoken(base, i, T_IE_KEY) || return 0
    id, i = index(base, i + T_IE_KEY.len)
    i != 0 && hastoken(base, i, T_END1) || return 0
    nextnode(e, id) || return 0
    addnode!(e, id, Node(Bound, Int32(n)))
    i + T_END1.len
end

# The universe list `[a,b,...]` after `"us":[` collected into `e.levelbuf`;
# returns the offset after the closing bracket, or zero.
@inline levelindex(e::ExportEnv, x::Int, ::Val{true}) = x < length(e.levels) ? x + 1 : 0
@inline levelindex(e::ExportEnv, x::Int, ::Val{false}) = Int(compactref(e.levels, e.levelids, x))

@inline function levellist!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    empty!(e.levelbuf)
    byteat(base, p) == UInt8(']') && return p + 1
    e.levelids.firstgap == typemax(Int32) ?
    levellist!(e, base, p, Val(true)) : levellist!(e, base, p, Val(false))
end

@inline function levellist!(e::ExportEnv, base::Ptr{UInt8}, p::Int, dense::Val)::Int
    buf = e.levelbuf
    while true
        x, p = index(base, p)
        p != 0 || return 0
        i = levelindex(e, x, dense)
        i != 0 || return 0
        push!(buf, e.levels[i])
        c = byteat(base, p)
        c == UInt8(']') && return p + 1
        c == UInt8(',') || return 0
        p += 1
    end
end

@inline function fastconst!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_CONST) || return 0
    name, i = index(base, p + T_CONST.len)
    i != 0 && hastoken(base, i, T_US) || return 0
    i = levellist!(e, base, i + T_US.len)
    i != 0 && hastoken(base, i, T_IE) || return 0
    id, i = index(base, i + T_IE.len)
    i != 0 && hastoken(base, i, T_END1) || return 0
    nextnode(e, id) && densename(e, name) ||
        return sparseconst!(e, id, name) ? i + T_END1.len : 0
    addnode!(e, id, Node(ConstTerm, e.names[name+1], levelsid(e, e.levelbuf)))
    i + T_END1.len
end

# The length of the unescaped UTF-8 text at `p` before its closing quote,
# or -1 for escapes, invalid Unicode or control bytes.
@inline function textlength(base::Ptr{UInt8}, p::Int)::Int
    n = 0
    while true
        w = load64(base + (p - 1 + n))
        quote_ = w ⊻ 0x2222222222222222
        slash = w ⊻ 0x5c5c5c5c5c5c5c5c
        special =
            ((quote_ - 0x0101010101010101) & ~quote_) | ((slash - 0x0101010101010101) & ~slash) |
            ((w - 0x2020202020202020) & ~w) | w
        special &= 0x8080808080808080
        if special != 0
            i = n + (trailing_zeros(special) >> 3)
            c = byteat(base, p + i)
            c == 0x22 && return i
            return c >= 0x80 ? utf8textlength(base, p, i) : -1
        end
        n += 8
    end
end
# The prefix is ASCII. Validate the unescaped suffix within the input block.
@noinline function utf8textlength(base::Ptr{UInt8}, p::Int, first::Int)::Int
    n = first
    while true
        c = byteat(base, p + n)
        if c == 0x22
            bytes = unsafe_wrap(Vector{UInt8}, base + (p - 1 + first), n - first)
            return isvalid(String, bytes) ? n : -1
        end
        (c < 0x20 || c == 0x5c) && return -1
        n += 1
    end
end
@inline function pushname!(e::ExportEnv, id::Int, name::Int32)::Bool
    e.nameids.firstgap == typemax(Int32) && id == length(e.names) || return false
    push!(e.names, name)
    true
end
# The rest of `{"in":I,"str":{"pre":P,"str":"..."}}` after `"str":"`.
@inline function fasttext!(e::ExportEnv, base::Ptr{UInt8}, p::Int, id::Int, parent::Int)::Int
    n = textlength(base, p)
    n >= 0 && hastoken(base, p + n, T_STR_END) && densename(e, parent) || return 0
    name = internname!(e.parts, e.names[parent+1], base + (p - 1), n, Val(false))
    pushname!(e, id, name) ? p + n + T_STR_END.len : 0
end
# The rest of `{"in":I,"num":{"i":V,"pre":P}}` after `"i":`.
@inline function fastnumber!(e::ExportEnv, base::Ptr{UInt8}, p::Int, id::Int)::Int
    value, i = wideindex(base, p)
    i != 0 && hastoken(base, i, T_PRE) || return 0
    parent, i = index(base, i + T_PRE.len)
    i != 0 && hastoken(base, i, T_END2) || return 0
    densename(e, parent) || return 0
    name = internnumber!(e.parts, e.names[parent+1], value)
    pushname!(e, id, name) ? i + T_END2.len : 0
end
@inline function fastname!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    hastoken(base, p, T_IN) || return 0
    id, i = index(base, p + T_IN.len)
    i != 0 && e.nameids.firstgap == typemax(Int32) && id == length(e.names) || return 0
    if hastoken(base, i, T_STR_PRE)
        parent, j = index(base, i + T_STR_PRE.len)
        j != 0 && hastoken(base, j, T_STR_KEY) || return 0
        return fasttext!(e, base, j + T_STR_KEY.len, id, parent)
    end
    hastoken(base, i, T_NUM_I) ? fastnumber!(e, base, i + T_NUM_I.len, id) : 0
end

# Dispatch on the first key of the record.
@inline function fastrecord!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    c = byteat(base, p + 2)
    c == UInt8('a') && return fastapp!(e, base, p)
    if c == UInt8('i')
        c = byteat(base, p + 3)
        c == UInt8('n') && return fastname!(e, base, p)
        return c == UInt8('l') ? fastlevel!(e, base, p) : fastie!(e, base, p)
    end
    c == UInt8('f') && return fastforall!(e, base, p)
    c == UInt8('c') && return fastconst!(e, base, p)
    c == UInt8('b') && return fastbvar!(e, base, p)
    0
end

# The common theorem, definition and opaque layouts store up to eight raw
# universe parameter IDs inline. Other layouts use the general reader.
const T_THM = Token("{\"thm\":{\"all\":[")
const T_DEF = Token("{\"def\":{\"all\":[")
const T_OPAQUE = Token("{\"opaque\":{\"all\":[")
const T_HINTS = Token("],\"hints\":")
const T_ABBREV = Token("\"abbrev\",\"levelParams\":[")
const T_OPAQUE_HINT = Token("\"opaque\",\"levelParams\":[")
const T_REGULAR = Token("{\"regular\":")
const T_REGULAR_END = Token("},\"levelParams\":[")
const T_SAFE = Token("],\"isUnsafe\":false")
const T_LEVELPARAMS = Token(",\"levelParams\":[")
const T_PARAMS = Token("],\"levelParams\":[")
const T_THM_NAME = Token("],\"name\":")
const T_THM_TYPE = Token(",\"type\":")
const T_SAFE_TYPE = Token(",\"safety\":\"safe\",\"type\":")
const T_VALUE = Token(",\"value\":")

# A constant whose layout proves it safe. `hint` is the definition's unfolding
# height (see `hintheight`) and zero for theorems and opaque constants.
struct ConstantFields
    allid::Int32
    params::NTuple{8,Int32}
    nparams::Int
    name::Int32
    type::Int32
    value::Int32
    hint::Int
end

function theoremparams(base::Ptr{UInt8}, p::Int)
    params = ntuple(_ -> Int32(0), Val(8))
    n = 0
    byteat(base, p) == UInt8(']') && return params, n, p
    while n < 8
        x, p = index(base, p)
        p != 0 || return params, n, 0
        n += 1
        params = Base.setindex(params, Int32(x), n)
        c = byteat(base, p)
        c == UInt8(']') && return params, n, p
        c == UInt8(',') || return params, n, 0
        p += 1
    end
    params, n, 0
end

# Match `],"name":N<typetoken>T,"value":V}}` and return (N, T, V, offset after) or zeros.
@inline function constanttail(base::Ptr{UInt8}, i::Int, typetoken::Token)::NTuple{4,Int}
    hastoken(base, i, T_THM_NAME) || return (0, 0, 0, 0)
    id, i = index(base, i + T_THM_NAME.len)
    i != 0 && hastoken(base, i, typetoken) || return (0, 0, 0, 0)
    ty, i = index(base, i + typetoken.len)
    i != 0 && hastoken(base, i, T_VALUE) || return (0, 0, 0, 0)
    val, i = index(base, i + T_VALUE.len)
    i != 0 && hastoken(base, i, T_END2) || return (0, 0, 0, 0)
    (id, ty, val, i)
end

function fasttheorem!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    hastoken(base, p, T_THM) || return false
    allid, i = index(base, p + T_THM.len)
    i != 0 && hastoken(base, i, T_PARAMS) || return false
    params, nparams, i = theoremparams(base, i + T_PARAMS.len)
    i != 0 || return false
    id, ty, val, i = constanttail(base, i, T_THM_TYPE)
    i != 0 || return false
    f(e, "thm", ConstantFields(Int32(allid), params, nparams, Int32(id), Int32(ty), Int32(val), 0))
    true
end

# The unfolding height of the hint after `"hints":` and the offset after the
# following `"levelParams":[`, or zeros.
@inline function hintfields(base::Ptr{UInt8}, p::Int)::Tuple{Int,Int}
    hastoken(base, p, T_ABBREV) && return (typemax(Int), p + T_ABBREV.len)
    hastoken(base, p, T_OPAQUE_HINT) && return (0, p + T_OPAQUE_HINT.len)
    hastoken(base, p, T_REGULAR) || return (0, 0)
    height, i = index(base, p + T_REGULAR.len)
    i != 0 && hastoken(base, i, T_REGULAR_END) ? (height + 1, i + T_REGULAR_END.len) : (0, 0)
end

function fastdef!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    hastoken(base, p, T_DEF) || return false
    allid, i = index(base, p + T_DEF.len)
    i != 0 && hastoken(base, i, T_HINTS) || return false
    hint, i = hintfields(base, i + T_HINTS.len)
    i != 0 || return false
    params, nparams, i = theoremparams(base, i)
    i != 0 || return false
    id, ty, val, i = constanttail(base, i, T_SAFE_TYPE)
    i != 0 || return false
    f(e, "def", ConstantFields(Int32(allid), params, nparams, Int32(id), Int32(ty), Int32(val), hint))
    true
end

function fastopaque!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    hastoken(base, p, T_OPAQUE) || return false
    allid, i = index(base, p + T_OPAQUE.len)
    i != 0 && hastoken(base, i, T_SAFE) || return false
    hastoken(base, i + T_SAFE.len, T_LEVELPARAMS) || return false
    params, nparams, i = theoremparams(base, i + T_SAFE.len + T_LEVELPARAMS.len)
    i != 0 || return false
    id, ty, val, i = constanttail(base, i, T_THM_TYPE)
    i != 0 || return false
    f(e, "opaque", ConstantFields(Int32(allid), params, nparams, Int32(id), Int32(ty), Int32(val), 0))
    true
end

# Whether a compact constant record at `p` was recognized and passed to `f`.
function fastdeclaration!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    c = byteat(base, p + 2)
    c == UInt8('t') && return fasttheorem!(f, e, base, p)
    c == UInt8('d') && return fastdef!(f, e, base, p)
    c == UInt8('o') && return fastopaque!(f, e, base, p)
    false
end
