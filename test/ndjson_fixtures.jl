# Build small NDJSON exports for the tests. Objects are written with sorted keys,
# which is the layout `lean4export` produces; a `Style` selects other layouts.
const HEADER = """{"meta":{"format":{"version":"3.1.0"}}}"""

struct Style
    colon::String
    comma::String
    pad::String
    reverse::Bool
end
Style(; colon = ":", comma = ",", pad = "", reverse = false) = Style(colon, comma, pad, reverse)
const CANONICAL = Style()
const SPACED = Style(colon = " : ", comma = " , ", pad = " ")
const REVERSED = Style(reverse = true)

fixturejson(x; style = CANONICAL) = sprint(writefixturejson, x, style)

function writefixturejson(io, text::AbstractString, ::Style)
    print(io, '"')
    for c in text
        if c in ('"', '\\')
            print(io, '\\', c)
        elseif c < ' '
            print(io, "\\u", string(UInt32(c); base = 16, pad = 4))
        else
            print(io, c)
        end
    end
    print(io, '"')
end

writefixturejson(io, x::Integer, ::Style) = print(io, x)
writefixturejson(io, x::Bool, ::Style) = print(io, x)
writefixturejson(io, ::Nothing, ::Style) = print(io, "null")

function writefixturejson(io, values::Union{Tuple,AbstractVector}, s::Style)
    print(io, '[', isempty(values) ? "" : s.pad)
    for (i, value) in enumerate(values)
        i == 1 || print(io, s.comma)
        writefixturejson(io, value, s)
    end
    print(io, isempty(values) ? "" : s.pad, ']')
end

function writefixturejson(io, fields::Union{NamedTuple,AbstractDict}, s::Style)
    items = sort!([String(k) => v for (k, v) in pairs(fields)]; by = first, rev = s.reverse)
    print(io, '{', s.pad)
    for (i, (key, value)) in enumerate(items)
        i == 1 || print(io, s.comma)
        writefixturejson(io, key, s)
        print(io, s.colon)
        writefixturejson(io, value, s)
    end
    print(io, s.pad, '}')
end

# An export under construction. Rows are objects or already rendered lines. IDs 0 of
# names and levels are the anonymous name and level zero, so assignment starts at 1.
mutable struct Export
    rows::Vector{Any}
    names::Int
    levels::Int
    exprs::Int
end
Export() = Export(Any[], 1, 1, 0)

function Export(lines::AbstractVector{<:AbstractString})
    function next(pattern)
        found = (match(pattern, line) for line in lines)
        return maximum((parse(Int, m[1]) for m in found if m !== nothing); init = -1) + 1
    end
    rows = Any[line for line in lines[2:end]]
    return Export(rows, max(next(r"^\{\"in\":(\d+)"), 1), max(next(r"^\{\"il\":(\d+)"), 1), next(r"\"ie\":(\d+)"))
end

function add!(x::Export, row)
    push!(x.rows, row)
    return length(x.rows)
end

function name!(x::Export, part::Union{AbstractString,Integer}, pre = 0)
    id = x.names
    x.names += 1
    row =
        part isa AbstractString ? (; var"in" = id, str = (; pre, str = part)) :
        (; var"in" = id, num = (; i = part, pre))
    add!(x, row)
    return id
end
function path!(x::Export, parts::AbstractString...)
    pre = 0
    for part in parts
        pre = name!(x, part, pre)
    end
    return pre
end

function level!(x::Export, field::Symbol, value)
    id = x.levels
    x.levels += 1
    add!(x, NamedTuple{(:il, field)}((id, value)))
    return id
end
lsucc!(x::Export, l) = level!(x, :succ, l)
lparam!(x::Export, name) = level!(x, :param, name)
lmax!(x::Export, a, b) = level!(x, :max, [a, b])
limax!(x::Export, a, b) = level!(x, :imax, [a, b])

function expr!(x::Export, field::Symbol, value)
    id = x.exprs
    x.exprs += 1
    add!(x, NamedTuple{(:ie, field)}((id, value)))
    return id
end
esort!(x::Export, level) = expr!(x, :sort, level)
ebvar!(x::Export, i) = expr!(x, :bvar, i)
econst!(x::Export, name, us = Int[]) = expr!(x, :const, (; name, us))
enat!(x::Export, n) = expr!(x, :natVal, string(n))
eapp!(x::Export, fn, arg) = expr!(x, :app, (; fn, arg))
eapp!(x::Export, fn, arg, args...) = eapp!(x, eapp!(x, fn, arg), args...)
binder(type, body, name, info) = (; binderInfo = info, body, name, type)
epi!(x::Export, type, body; name = 0, info = "default") = expr!(x, :forallE, binder(type, body, name, info))
elam!(x::Export, type, body; name = 0, info = "default") = expr!(x, :lam, binder(type, body, name, info))

function axiom!(x::Export, name, type; params = Int[])
    add!(x, (; axiom = (; isUnsafe = false, levelParams = params, name, type)))
end
function def!(x::Export, name, type, value; params = Int[], hints = "abbrev", safety = "safe")
    add!(x, (; def = (; all = [name], hints, levelParams = params, name, safety, type, value)))
end
function opaque!(x::Export, name, type, value; params = Int[], unsafe = false)
    add!(x, (; opaque = (; all = [name], isUnsafe = unsafe, levelParams = params, name, type, value)))
end
function thm!(x::Export, name, type, value; params = Int[])
    add!(x, (; thm = (; all = [name], levelParams = params, name, type, value)))
end
function elet!(x::Export, type, value, body; name = 0, nondep = false)
    expr!(x, :letE, (; body, name, nondep, type, value))
end
eproj!(x::Export, typename, source, idx) = expr!(x, :proj, (; idx, var"struct" = source, typeName = typename))

# The export text; `eol` separates records and `final` ends the last one.
function exporttext(x::Export; style = CANONICAL, eol = "\n", final = true)
    lines = [HEADER; [r isa AbstractString ? r : fixturejson(r; style) for r in x.rows]]
    return join(lines, eol) * (final ? eol : "")
end

# The first line of `text` that begins with `prefix` and its index in the lines.
function findrow(lines, prefix)
    i = findfirst(startswith(prefix), lines)
    i === nothing && error("no row starting with $prefix")
    return i
end

# The ID of the name `parts`, given as the components after the anonymous name.
function nameid(lines, parts...)
    pre = 0
    for part in parts
        key =
            part isa AbstractString ? "\"str\":{\"pre\":$pre,\"str\":$(fixturejson(part))}}" :
            "\"num\":{\"i\":$part,\"pre\":$pre}}"
        row = lines[findfirst(l -> startswith(l, "{\"in\":") && endswith(l, key), lines)]
        pre = parse(Int, match(r"^\{\"in\":(\d+)", row)[1])
    end
    return pre
end
