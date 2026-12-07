module StyleCheck

using Base.JuliaSyntax

struct Violation
    path::String
    line::Int
    rule::Symbol
    message::String
end

nodekind(node) = string(JuliaSyntax.kind(node))
nodechildren(node) = something(JuliaSyntax.children(node), ())
lineat(starts, byte) = searchsortedlast(starts, byte)

function source_lines(source)
    starts = Int[1]
    for (i, b) in enumerate(codeunits(source))
        b == 0x0a && push!(starts, i + 1)
    end
    return starts
end

function meaningful_lines(source, starts)
    meaningful = falses(length(starts))
    for token in JuliaSyntax.tokenize(source)
        string(JuliaSyntax.kind(token)) == "Comment" && continue
        line = lineat(starts, Int(first(token.range)))
        for i in token.range
            b = codeunit(source, Int(i))
            if b == 0x0a
                line += 1
            elseif !(b in (0x20, 0x09, 0x0d, 0x0b, 0x0c))
                meaningful[line] = true
            end
        end
    end
    return cumsum(meaningful)
end

function check_physical_lines!(violations, source, path)
    for (line, text) in enumerate(split(source, '\n'; keepempty = true))
        width = length(text) + 3 * count(==('\t'), text) - endswith(text, "\r")
        width > 120 && push!(violations, Violation(path, line, :width, "line has $width characters (maximum 120)"))
        indent = 0
        for c in text
            c == ' ' ? (indent += 1) : c == '\t' ? (indent += 4) : break
        end
        indent > 16 && push!(violations, Violation(path, line, :indent, "indentation is $indent (maximum 16)"))
    end
end

function check_definition!(violations, node, start, starts, counts, path)
    firstline = lineat(starts, start)
    lastline = lineat(starts, last(JuliaSyntax.byte_range(node)))
    count = counts[lastline] - (firstline == 1 ? 0 : counts[firstline-1])
    count > 20 && push!(violations, Violation(path, firstline, :length,
        "definition has $count meaningful lines (maximum 20)"))
end

function visit!(violations, node, wrapper, starts, counts, path)
    kind = nodekind(node)
    firstbyte = first(JuliaSyntax.byte_range(node))
    start = wrapper == 0 ? firstbyte : wrapper
    if kind in ("function", "macro", "->", "do")
        check_definition!(violations, node, start, starts, counts, path)
    end
    for child in nodechildren(node)
        childkind = nodekind(child)
        wrapped = kind in ("doc", "macrocall") && childkind in ("doc", "macrocall", "function", "macro")
        visit!(violations, child, wrapped ? start : 0, starts, counts, path)
    end
end

function parse_source(source, path, starts, violations)
    try
        return JuliaSyntax.parseall(JuliaSyntax.SyntaxNode, source)
    catch error
        error isa JuliaSyntax.ParseError || rethrow()
        for diagnostic in error.diagnostics
            diagnostic.level == :error || continue
            line = lineat(starts, diagnostic.first_byte)
            push!(violations, Violation(path, line, :parse, diagnostic.message))
        end
        return nothing
    end
end

function check_source(source::AbstractString, path::AbstractString)
    text = String(source)
    filename = String(path)
    violations = Violation[]
    starts = source_lines(text)
    check_physical_lines!(violations, text, filename)
    tree = parse_source(text, filename, starts, violations)
    isnothing(tree) || visit!(violations, tree, 0, starts, meaningful_lines(text, starts), filename)
    return violations
end

function collect_files!(files, path)
    if isfile(path) && !islink(path)
        endswith(path, ".jl") && push!(files, path)
    elseif isdir(path) && !islink(path)
        for entry in readdir(path; join = true)
            startswith(basename(entry), ".") || collect_files!(files, entry)
        end
    end
    return files
end

function check_files(files)
    violations = Violation[]
    for file in sort!(unique!(files))
        append!(violations, check_source(read(file, String), file))
    end
    return violations
end

function check_repository(root::AbstractString)
    files = String[]
    for entry in readdir(root; join = true)
        if isfile(entry) && !islink(entry) && endswith(entry, ".jl")
            push!(files, entry)
        elseif basename(entry) in ("src", "bin", "bench", "test", "scripts")
            collect_files!(files, entry)
        end
    end
    return check_files(files)
end

function main(args)
    if isempty(args)
        violations = check_repository(dirname(@__DIR__))
    else
        files = String[]
        invalid = filter(path -> islink(path) || !(isdir(path) || (isfile(path) && endswith(path, ".jl"))), args)
        for path in invalid
            println(stderr, "$path: invalid path")
        end
        isempty(invalid) || return 1
        foreach(path -> collect_files!(files, path), args)
        violations = check_files(files)
    end
    for v in violations
        println(stderr, "$(v.path):$(v.line): $(v.rule): $(v.message)")
    end
    return isempty(violations) ? 0 : 1
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    exit(StyleCheck.main(ARGS))
end
