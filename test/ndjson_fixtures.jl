# Build small NDJSON exports for the tests. Objects are written with sorted keys,
# which is the layout `lean4export` produces; a `Style` selects other layouts.
const HEADER = """{"meta":{"format":{"version":"3.1.0"}}}"""

struct Style
    colon::String
    comma::String
    pad::String
    reverse::Bool
end
function Style(; colon = ":", comma = ",", pad = "", reverse = false)
    return Style(colon, comma, pad, reverse)
end
const CANONICAL = Style()
const SPACED = Style(; colon = " : ", comma = " , ", pad = " ")
const REVERSED = Style(; reverse = true)

function fixturejson(x; style = CANONICAL)
    return sprint(writefixturejson, x, style)
end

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
    return print(io, '"')
end

function writefixturejson(io, x::Integer, ::Style)
    return print(io, x)
end
function writefixturejson(io, x::Bool, ::Style)
    return print(io, x)
end
function writefixturejson(io, ::Nothing, ::Style)
    return print(io, "null")
end

function writefixturejson(io, values::Union{Tuple, AbstractVector}, s::Style)
    print(io, '[', isempty(values) ? "" : s.pad)
    for (i, value) in enumerate(values)
        if !(i == 1)
            print(io, s.comma)
        end
        writefixturejson(io, value, s)
    end
    return print(io, isempty(values) ? "" : s.pad, ']')
end

function writefixturejson(io, fields::Union{NamedTuple, AbstractDict}, s::Style)
    items = sort!([String(k) => v for (k, v) in pairs(fields)]; by = first, rev = s.reverse)
    print(io, '{', s.pad)
    for (i, (key, value)) in enumerate(items)
        if !(i == 1)
            print(io, s.comma)
        end
        writefixturejson(io, key, s)
        print(io, s.colon)
        writefixturejson(io, value, s)
    end
    return print(io, s.pad, '}')
end

# An export under construction. Rows are objects or already rendered lines. IDs 0 of
# names and levels are the anonymous name and level zero, so assignment starts at 1.
mutable struct Export
    rows::Vector{Any}
    names::Int
    levels::Int
    exprs::Int
end
function Export()
    return Export(Any[], 1, 1, 0)
end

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

function name!(x::Export, part::Union{AbstractString, Integer}, pre = 0)
    id = x.names
    x.names += 1
    row = if part isa AbstractString
        (; var"in" = id, str = (; pre, str = part))
    else
        (; var"in" = id, num = (; i = part, pre))
    end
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
function lsucc!(x::Export, l)
    return level!(x, :succ, l)
end
function lparam!(x::Export, name)
    return level!(x, :param, name)
end
function lmax!(x::Export, a, b)
    return level!(x, :max, [a, b])
end
function limax!(x::Export, a, b)
    return level!(x, :imax, [a, b])
end

function expr!(x::Export, field::Symbol, value)
    id = x.exprs
    x.exprs += 1
    add!(x, NamedTuple{(:ie, field)}((id, value)))
    return id
end
function esort!(x::Export, level)
    return expr!(x, :sort, level)
end
function ebvar!(x::Export, i)
    return expr!(x, :bvar, i)
end
function econst!(x::Export, name, us = Int[])
    return expr!(x, :const, (; name, us))
end
function enat!(x::Export, n)
    return expr!(x, :natVal, string(n))
end
function eapp!(x::Export, fn, arg)
    return expr!(x, :app, (; fn, arg))
end
function eapp!(x::Export, fn, arg, args...)
    return eapp!(x, eapp!(x, fn, arg), args...)
end
function binder(type, body, name, info)
    return (; binderInfo = info, body, name, type)
end
function epi!(x::Export, type, body; name = 0, info = "default")
    return expr!(x, :forallE, binder(type, body, name, info))
end
function elam!(x::Export, type, body; name = 0, info = "default")
    return expr!(x, :lam, binder(type, body, name, info))
end

function axiom!(x::Export, name, type; params = Int[])
    return add!(x, (; axiom = (; isUnsafe = false, levelParams = params, name, type)))
end
function def!(x::Export, name, type, value; params = Int[], hints = "abbrev", safety = "safe")
    return add!(x, (; def = (; all = [name], hints, levelParams = params, name, safety, type, value)))
end
function opaque!(x::Export, name, type, value; params = Int[], unsafe = false)
    return add!(x, (; opaque = (; all = [name], isUnsafe = unsafe, levelParams = params, name, type, value)))
end
function thm!(x::Export, name, type, value; params = Int[])
    return add!(x, (; thm = (; all = [name], levelParams = params, name, type, value)))
end
function elet!(x::Export, type, value, body; name = 0, nondep = false)
    return expr!(x, :letE, (; body, name, nondep, type, value))
end
function eproj!(x::Export, typename, source, idx)
    return expr!(x, :proj, (; idx, var"struct" = source, typeName = typename))
end

# The export text; `eol` separates records and `final` ends the last one.
function exporttext(x::Export; style = CANONICAL, eol = "\n", final = true)
    lines = [HEADER; [r isa AbstractString ? r : fixturejson(r; style) for r in x.rows]]
    return join(lines, eol) * (final ? eol : "")
end

# The first line of `text` that begins with `prefix` and its index in the lines.
function findrow(lines, prefix)
    i = findfirst(startswith(prefix), lines)
    if i === nothing
        error("no row starting with $prefix")
    end
    return i
end

# The ID of the name `parts`, given as the components after the anonymous name.
function nameid(lines, parts...)
    pre = 0
    for part in parts
        key = if part isa AbstractString
            "\"str\":{\"pre\":$pre,\"str\":$(fixturejson(part))}}"
        else
            "\"num\":{\"i\":$part,\"pre\":$pre}}"
        end
        function matchesrow(l)
            return startswith(l, "{\"in\":") && endswith(l, key)
        end
        row = lines[findfirst(matchesrow, lines)]
        pre = parse(Int, match(r"^\{\"in\":(\d+)", row)[1])
    end
    return pre
end
