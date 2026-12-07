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
    ids::Dict{LevelNode,Int32}
    equalities::Dict{Tuple{Int32,Int32},Bool}
end
Universes() = Universes([LevelNode(LZero, 0, 0)], Bool[false], Int32[0], Dict(), Dict())
const ZERO = Int32(1)

function addlevel!(u, node, hasparams)
    push!(u.nodes, node)
    push!(u.hasparams, hasparams)
    push!(u.successors, 0)
    Int32(length(u.nodes))
end

function universe!(u, tag, a, b = 0)::Int32
    if tag == LSucc
        return successor!(u, a)
    elseif tag == LMax
        (a == ZERO || a == b) && return b
        b == ZERO && return a
        a, b = minmax(a, b)
    elseif tag == LIMax
        b == ZERO && return ZERO
        (a == ZERO || a == b) && return b
        u.nodes[b].tag == LSucc && return universe!(u, LMax, a, b)
    end
    node = LevelNode(tag, a, b)
    get!(u.ids, node) do
        addlevel!(u, node, node.tag == LParam || u.hasparams[node.a] || u.hasparams[node.b])
    end
end

function successor!(u, a)
    known = u.successors[a]
    known != 0 && return known
    result = addlevel!(u, LevelNode(LSucc, a, 0), u.hasparams[a])
    u.successors[a] = result
    result
end

# An imax tests whether its right operand vanishes. Split only on parameters
# needed by those tests. In each branch the result is a max of affine atoms.
function uform(u, id, assumptions, offset = 0)::Union{Dict{Int32,Int},Int32}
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
    right isa Int32 && return right
    mergeforms(u, n, assumptions, offset, right)
end

function mergeforms(u, n, assumptions, offset, right)
    if n.tag == LIMax && all(iszero, values(right))
        for p in keys(right)
            p != 0 && return p
        end
        return Dict(Int32(0) => offset)
    end
    left = uform(u, n.a, assumptions, offset)
    left isa Int32 && return left
    for (p, k) in right
        left[p] = max(get(left, p, -1), k + offset)
    end
    if haskey(left, 0) && any(p != 0 && k >= left[0] for (p, k) in left)
        delete!(left, 0)
    end
    left
end

ueq(u, a, b)::Bool = a == b || unequalforms(u, a, b)
# Equality of distinct level terms, decided once per pair.
@noinline function unequalforms(u, a, b)::Bool
    # After constructor simplification every nonzero level is positive
    # when all parameters are one, so none is identically zero.
    (a == ZERO || b == ZERO) && return false
    get!(u.equalities, minmax(a, b)) do
        ueq(u, a, b, Dict{Int32,Int}())
    end
end

function ueq(u, a, b, assumptions)::Bool
    a == b && return true
    left, right = uform(u, a, assumptions), uform(u, b, assumptions)
    left isa Dict && right isa Dict && return left == right
    p = left isa Int32 ? left : right
    assumptions[p] = -1
    eqzero = ueq(u, a, b, assumptions)
    assumptions[p] = 1
    result = eqzero && ueq(u, a, b, assumptions)
    delete!(assumptions, p)
    result
end
