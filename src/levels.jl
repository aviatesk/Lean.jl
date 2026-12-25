@enum LevelTag::UInt8 LZero LParam LSucc LMax LIMax
struct LevelNode
    tag::LevelTag
    a::Int32
    b::Int32
end
struct Universes
    nodes::Vector{LevelNode}
    hasparams::Vector{Bool}
    successors::Vector{Int32}
    ids::Dict{LevelNode, Int32}
    equalities::Dict{Tuple{Int32, Int32}, Bool}
end
function Universes()
    return Universes([LevelNode(LZero, 0, 0)], Bool[false], Int32[0], Dict(), Dict())
end
const ZERO = Int32(1)

function addlevel!(u, node, hasparams)
    push!(u.nodes, node)
    push!(u.hasparams, hasparams)
    push!(u.successors, 0)
    return Int32(length(u.nodes))
end

function universe!(u, tag, a, b = 0)::Int32
    if tag == LSucc
        return successor!(u, a)
    elseif tag == LMax
        known = maxsimple(a, b)
        if known != 0
            return known
        end
        a, b = minmax(a, b)
    elseif tag == LIMax
        known = imaxsimple(u, a, b)
        if known != 0
            return known
        end
    end
    return internlevel!(u, LevelNode(tag, a, b))
end

# Constructor simplifications; zero means none applies (level ids are positive).
function maxsimple(a, b)::Int32
    if (a == ZERO || a == b)
        return b
    end
    return b == ZERO ? Int32(a) : Int32(0)
end

function imaxsimple(u, a, b)::Int32
    if b == ZERO
        return ZERO
    end
    if (a == ZERO || a == b)
        return b
    end
    return u.nodes[b].tag == LSucc ? universe!(u, LMax, a, b) : Int32(0)
end

function internlevel!(u, node::LevelNode)::Int32
    return get!(u.ids, node) do
        return addlevel!(u, node, (node.tag == LParam || u.hasparams[node.a] || u.hasparams[node.b]))
    end
end

function successor!(u, a)
    known = u.successors[a]
    if known != 0
        return known
    end
    result = addlevel!(u, LevelNode(LSucc, a, 0), u.hasparams[a])
    u.successors[a] = result
    return result
end

# An imax tests whether its right operand vanishes. Split only on parameters
# needed by those tests. In each branch the result is a max of affine atoms.
function uform(u, id, assumptions, offset = 0)::Union{Dict{Int32, Int}, Int32}
    n = u.nodes[id]
    if n.tag == LZero
        return Dict(Int32(0) => offset)
    elseif n.tag == LParam
        sign = get(assumptions, n.a, 0)
        return sign < 0 ? Dict(Int32(0) => offset) : Dict(n.a => offset + sign)
    elseif n.tag == LSucc
        return uform(u, n.a, assumptions, offset + 1)
    end
    right = uform(u, n.b, assumptions)
    if right isa Int32
        return right
    end
    return mergeforms(u, n, assumptions, offset, right)
end

function mergeforms(u, n, assumptions, offset, right)
    if n.tag == LIMax && all(iszero, values(right))
        for p in keys(right)
            if p != 0
                return p
            end
        end
        return Dict(Int32(0) => offset)
    end
    left = uform(u, n.a, assumptions, offset)
    if left isa Int32
        return left
    end
    for (p, k) in right
        left[p] = max(get(left, p, -1), k + offset)
    end
    return dropzero!(left)
end

# The zero atom is subsumed once some other atom reaches its offset.
function dropzero!(left)
    if haskey(left, 0) && any((p != 0 && k >= left[0]) for (p, k) in left)
        delete!(left, 0)
    end
    return left
end

ueq(u, a, b)::Bool = a == b || unequalforms(u, a, b)
# Equality of distinct level terms, decided once per pair.
@noinline function unequalforms(u, a, b)::Bool
    # After constructor simplification every nonzero level is positive
    # when all parameters are one, so none is identically zero.
    if (a == ZERO || b == ZERO)
        return false
    end
    return get!(u.equalities, minmax(a, b)) do
        return samemaxterms(u, a, b) || ueq(u, a, b, Dict{Int32, Int}())
    end
end

# Max is associative, commutative and idempotent even over imax terms.
# Compare sets of its operands before splitting on parameter positivity.
function samemaxterms(u, a, b)::Bool
    if !(u.nodes[a].tag == LMax && u.nodes[b].tag == LMax)
        return false
    end
    return maxterms(u, a) == maxterms(u, b)
end

function maxterms(u, id)
    terms = Set{Int32}()
    seen = Set{Int32}()
    stack = Int32[id]
    while !isempty(stack)
        i = pop!(stack)
        if i in seen
            continue
        end
        push!(seen, i)
        n = u.nodes[i]
        if n.tag == LMax
            push!(stack, n.a, n.b)
        else
            push!(terms, i)
        end
    end
    return terms
end

function ueq(u, a, b, assumptions)::Bool
    if a == b
        return true
    end
    left, right = uform(u, a, assumptions), uform(u, b, assumptions)
    if left isa Dict && right isa Dict
        return left == right
    end
    p = left isa Int32 ? left : right
    assumptions[p] = -1
    eqzero = ueq(u, a, b, assumptions)
    assumptions[p] = 1
    result = eqzero && ueq(u, a, b, assumptions)
    delete!(assumptions, p)
    return result
end
