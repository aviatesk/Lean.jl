# Generate small NDJSON records for tests that vary their declarations.
fixturejson(x) = sprint(writefixturejson, x)

function writefixturejson(io, text::AbstractString)
    print(io, '"')
    for c in text
        if c in ('"', '\\')
            print(io, '\\', c)
        elseif c < ' '
            print(io, "\\u", string(UInt32(c); base=16, pad=4))
        else
            print(io, c)
        end
    end
    print(io, '"')
end

writefixturejson(io, x::Integer) = print(io, x)
writefixturejson(io, ::Nothing) = print(io, "null")

function writefixturejson(io, values::Union{Tuple,AbstractVector})
    print(io, '[')
    for (i, value) in enumerate(values)
        i == 1 || print(io, ',')
        writefixturejson(io, value)
    end
    print(io, ']')
end

function writefixturejson(io, fields::Union{NamedTuple,AbstractDict})
    print(io, '{')
    for (i, (key, value)) in enumerate(pairs(fields))
        i == 1 || print(io, ',')
        writefixturejson(io, String(key))
        print(io, ':')
        writefixturejson(io, value)
    end
    print(io, '}')
end
