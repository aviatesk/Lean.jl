# The compact NDJSON reader shares this cursor with the fallback.
mutable struct Cursor{S<:AbstractString}
    text::S
    i::Int
end

@inline function eat!(c, token)
    c.i + sizeof(token) - 1 <= sizeof(c.text) || return false
    @inbounds for j in 1:sizeof(token)
        codeunit(c.text, c.i + j - 1) == codeunit(token, j) || return false
    end
    c.i += sizeof(token)
    return true
end

@inline jsonpeek(c) = c.i <= sizeof(c.text) ? codeunit(c.text, c.i) : UInt8(0)

function jsonspace!(c)
    while jsonpeek(c) in (0x20, 0x09, 0x0d, 0x0a)
        c.i += 1
    end
end

jsonerror(c, message) = throw(ArgumentError("JSON byte $(c.i): $message"))

function jsonexpect!(c, token)
    eat!(c, token) || jsonerror(c, "expected $(repr(token))")
end

function jsonhex!(c)
    value = 0
    for _ in 1:4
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

function jsonescape!(io, c)
    byte = jsonpeek(c)
    c.i += 1
    if byte == UInt8('u')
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
    else
        codes = (0x22, 0x5c, 0x2f, 0x62, 0x66, 0x6e, 0x72, 0x74)
        decoded = (0x22, 0x5c, 0x2f, 0x08, 0x0c, 0x0a, 0x0d, 0x09)
        index = findfirst(==(byte), codes)
        isnothing(index) && jsonerror(c, "invalid escape")
        write(io, decoded[index])
    end
end

function jsonstring!(c)::String
    jsonexpect!(c, "\"")
    start = c.i
    buffer = nothing
    while c.i <= sizeof(c.text)
        byte = jsonpeek(c)
        if byte == 0x22
            result = if isnothing(buffer)
                String(SubString(c.text, start, prevind(c.text, c.i)))
            else
                write(buffer, @view codeunits(c.text)[start:c.i-1])
                String(take!(buffer))
            end
            isvalid(result) || jsonerror(c, "invalid UTF-8 in string")
            c.i += 1
            return result
        elseif byte == 0x5c
            isnothing(buffer) && (buffer = IOBuffer())
            write(buffer, @view codeunits(c.text)[start:c.i-1])
            c.i += 1
            jsonescape!(buffer, c)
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

function jsonnumber!(c)
    start = c.i
    eat!(c, "-")
    if eat!(c, "0")
        jsondigit(c) && jsonerror(c, "leading zero")
    else
        jsondigits!(c)
    end
    fraction = eat!(c, ".")
    fraction && jsondigits!(c)
    exponent = eat!(c, "e") || eat!(c, "E")
    if exponent
        eat!(c, "+") || eat!(c, "-")
        jsondigits!(c)
    end
    token = SubString(c.text, start, c.i - 1)
    (fraction || exponent) && return parse(Float64, token)
    small = tryparse(Int, token)
    return isnothing(small) ? parse(BigInt, token) : small
end

function jsonobject!(c, depth)
    fields = Dict{String,Any}()
    jsonspace!(c)
    eat!(c, "}") && return fields
    while true
        key = jsonstring!(c)
        haskey(fields, key) && jsonerror(c, "duplicate property $(repr(key))")
        jsonspace!(c)
        jsonexpect!(c, ":")
        fields[key] = jsonvalue!(c, depth)
        jsonspace!(c)
        eat!(c, "}") && return fields
        jsonexpect!(c, ",")
        jsonspace!(c)
    end
end

function jsonarray!(c, depth)
    values = Any[]
    jsonspace!(c)
    eat!(c, "]") && return values
    while true
        push!(values, jsonvalue!(c, depth))
        jsonspace!(c)
        eat!(c, "]") && return values
        jsonexpect!(c, ",")
    end
end

function jsonvalue!(c, depth)
    depth <= 1024 || jsonerror(c, "nesting limit exceeded")
    jsonspace!(c)
    byte = jsonpeek(c)
    byte == 0x22 && return jsonstring!(c)
    (byte == 0x2d || jsondigit(c)) && return jsonnumber!(c)
    eat!(c, "{") && return jsonobject!(c, depth + 1)
    eat!(c, "[") && return jsonarray!(c, depth + 1)
    eat!(c, "true") && return true
    eat!(c, "false") && return false
    eat!(c, "null") && return nothing
    jsonerror(c, "expected a value")
end

function readjson(text::AbstractString)
    c = Cursor(text, 1)
    value = jsonvalue!(c, 0)
    jsonspace!(c)
    c.i > sizeof(text) || jsonerror(c, "trailing content")
    return value
end
