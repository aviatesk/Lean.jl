# Cursor into a JSON record, with positions measured in bytes.
mutable struct Cursor{S<:AbstractString}
    text::S
    i::Int
end

@inline function eat!(c, token)
    c.i + sizeof(token) - 1 <= sizeof(c.text) || return false
    @inbounds for j = 1:sizeof(token)
        codeunit(c.text, c.i + j - 1) == codeunit(token, j) || return false
    end
    c.i += sizeof(token)
    return true
end

@inline jsonpeek(c) = c.i <= ncodeunits(c.text) ? (@inbounds codeunit(c.text, c.i)) : UInt8(0)
@inline function eat!(c, token::Char)
    jsonpeek(c) == UInt8(token) || return false
    c.i += 1
    true
end

function jsonspace!(c)
    while jsonpeek(c) in (0x20, 0x09, 0x0d, 0x0a)
        c.i += 1
    end
end

jsonerror(c, message) = throw(ArgumentError("JSON byte $(c.i): $message"))

@inline jsonexpect!(c, token) = eat!(c, token) || jsonexpected(c, token)
@noinline jsonexpected(c, token) = jsonerror(c, "expected $(repr(string(token)))")

function jsonhex!(c)
    value = 0
    for _ = 1:4
        byte = Int(jsonpeek(c))
        digit = if 0x30 <= byte <= 0x39
            byte - 0x30
        elseif 0x61 <= (byte | 0x20) <= 0x66
            (byte | 0x20) - 0x61 + 10
        else
            jsonerror(c, "invalid Unicode escape")
        end
        value = 16value + digit
        c.i += 1
    end
    return value
end

function jsonunicode!(io, c)
    value = jsonhex!(c)
    if 0xd800 <= value <= 0xdbff
        jsonexpect!(c, "\\u")
        low = jsonhex!(c)
        0xdc00 <= low <= 0xdfff || jsonerror(c, "invalid low surrogate")
        value = 0x10000 + (value - 0xd800) * 1024 + (low - 0xdc00)
    elseif 0xdc00 <= value <= 0xdfff
        jsonerror(c, "unpaired low surrogate")
    end
    print(io, Char(value))
end

function jsonescape!(io, c)
    byte = jsonpeek(c)
    c.i += 1
    byte == UInt8('u') && return jsonunicode!(io, c)
    codes = (0x22, 0x5c, 0x2f, 0x62, 0x66, 0x6e, 0x72, 0x74)
    decoded = (0x22, 0x5c, 0x2f, 0x08, 0x0c, 0x0a, 0x0d, 0x09)
    index = findfirst(==(byte), codes)
    isnothing(index) && jsonerror(c, "invalid escape")
    write(io, decoded[index])
end

# Reuse known unescaped object keys; other keys are still decoded as JSON strings.
const JSON_SCHEMA_KEYS =
    let keys = (
            "meta", "format", "version", "ie", "in", "il", "str", "num", "pre", "i", "succ", "param", "max", "imax",
            "app", "arg", "fn", "const", "name", "us", "forallE", "lam", "binderInfo", "body", "type", "bvar",
            "sort", "letE", "value", "proj", "typeName", "idx", "struct", "natVal", "strVal", "mdata", "expr",
            "def", "thm", "axiom", "opaque", "inductive", "quot", "all", "levelParams", "safety", "isUnsafe",
            "hints", "regular", "types", "ctors", "recs", "numParams", "numIndices", "numMotives", "numMinors",
            "numFields", "numNested", "isRec", "isReflexive", "induct", "cidx", "rules", "ctor", "nfields", "rhs",
            "kind", "mk", "lift", "ind", "k")
        Dict(key => key for key in keys)
    end

function rawjsonstring(c, start, ::Val{Key})::String where {Key}
    text = SubString(c.text, start, prevind(c.text, c.i))
    if Key
        known = get(JSON_SCHEMA_KEYS, text, nothing)
        isnothing(known) || return known
    end
    validjsonstring(c, String(text))
end
function validjsonstring(c, value::String)::String
    isvalid(value) || jsonerror(c, "invalid UTF-8 in string")
    value
end

function jsonstringresult!(c, start, buffer, key::Val)
    result = if isnothing(buffer)
        rawjsonstring(c, start, key)
    else
        write(buffer, @view codeunits(c.text)[start:c.i-1])
        validjsonstring(c, String(take!(buffer)))
    end
    c.i += 1
    result
end

function jsonstringescape!(c, start, buffer)
    isnothing(buffer) && (buffer = IOBuffer())
    write(buffer, @view codeunits(c.text)[start:c.i-1])
    c.i += 1
    jsonescape!(buffer, c)
    buffer
end

function jsonstring!(c, key::Val = Val(false))::String
    jsonexpect!(c, '"')
    start = c.i
    buffer = nothing
    while c.i <= sizeof(c.text)
        byte = jsonpeek(c)
        if byte == 0x22
            return jsonstringresult!(c, start, buffer, key)
        elseif byte == 0x5c
            buffer = jsonstringescape!(c, start, buffer)
            start = c.i
        elseif byte < 0x20
            jsonerror(c, "unescaped control character")
        else
            c.i += 1
        end
    end
    jsonerror(c, "unterminated string")
end

@inline jsondigit(c) = 0x30 <= jsonpeek(c) <= 0x39

function jsondigits!(c)
    jsondigit(c) || jsonerror(c, "expected a digit")
    while jsondigit(c)
        c.i += 1
    end
end

# The low machine word of the unsigned mantissa; wide integers are reparsed.
function jsoninteger!(c)
    i, text = c.i, c.text
    jsondigit(c) || jsonerror(c, "expected a digit")
    value = UInt(0)
    @inbounds while i <= ncodeunits(text)
        digit = (codeunit(text, i) - 0x30) % UInt
        digit <= 9 || break
        value = 10value + digit
        i += 1
    end
    c.i = i
    value
end
function jsonfloat!(c, start)
    eat!(c, '.') && jsondigits!(c)
    if eat!(c, 'e') || eat!(c, 'E')
        eat!(c, '+') || eat!(c, '-')
        jsondigits!(c)
    end
    parse(Float64, SubString(c.text, start, c.i - 1))
end
const JSON_INT_DIGITS = ndigits(typemax(Int)) - 1
function jsonnumber!(c)
    start = c.i
    negative = eat!(c, '-')
    digits = c.i
    value = if eat!(c, '0')
        jsondigit(c) && jsonerror(c, "leading zero")
        UInt(0)
    else
        jsoninteger!(c)
    end
    jsonpeek(c) in (0x2e, 0x65, 0x45) && return jsonfloat!(c, start)
    if c.i - digits <= JSON_INT_DIGITS
        return negative ? -Int(value) : Int(value)
    end
    token = SubString(c.text, start, c.i - 1)
    small = tryparse(Int, token)
    isnothing(small) ? parse(BigInt, token) : small
end

function jsonobject!(c, depth)
    fields = Dict{String,Any}()
    jsonspace!(c)
    eat!(c, '}') && return fields
    while true
        key = jsonstring!(c, Val(true))
        haskey(fields, key) && jsonerror(c, "duplicate property $(repr(key))")
        jsonspace!(c)
        jsonexpect!(c, ':')
        fields[key] = jsonvalue!(c, depth)
        jsonspace!(c)
        eat!(c, '}') && return fields
        jsonexpect!(c, ',')
        jsonspace!(c)
    end
end

function jsonarray!(c, depth)
    values = Any[]
    jsonspace!(c)
    eat!(c, ']') && return values
    while true
        push!(values, jsonvalue!(c, depth))
        jsonspace!(c)
        eat!(c, ']') && return values
        jsonexpect!(c, ',')
    end
end

function jsonvalue!(c, depth)
    depth <= 1024 || jsonerror(c, "nesting limit exceeded")
    jsonspace!(c)
    byte = jsonpeek(c)
    byte == 0x22 && return jsonstring!(c)
    (byte == 0x2d || 0x30 <= byte <= 0x39) && return jsonnumber!(c)
    if byte == UInt8('{')
        c.i += 1
        return jsonobject!(c, depth + 1)
    elseif byte == UInt8('[')
        c.i += 1
        return jsonarray!(c, depth + 1)
    end
    byte == UInt8('t') && eat!(c, "true") && return true
    byte == UInt8('f') && eat!(c, "false") && return false
    byte == UInt8('n') && eat!(c, "null") && return nothing
    jsonerror(c, "expected a value")
end

function readjson(text::AbstractString)
    c = Cursor(text, 1)
    value = jsonvalue!(c, 0)
    jsonspace!(c)
    c.i > sizeof(text) || jsonerror(c, "trailing content")
    return value
end
