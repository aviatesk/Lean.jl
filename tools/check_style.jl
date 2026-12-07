module StyleCheck

using Base.JuliaSyntax

struct Violation
    path::String
    line::Int
    rule::Symbol
    message::String
end

function nodekind(node)
    return string(JuliaSyntax.kind(node))
end
function nodechildren(node)
    return something(JuliaSyntax.children(node), ())
end
function lineat(starts, byte)
    return searchsortedlast(starts, byte)
end

function source_lines(source)
    starts = Int[1]
    for (i, b) in enumerate(codeunits(source))
        if b == 0x0a
            push!(starts, i + 1)
        end
    end
    return starts
end

function meaningful_lines(source, starts)
    meaningful = falses(length(starts))
    for token in JuliaSyntax.tokenize(source)
        if string(JuliaSyntax.kind(token)) == "Comment"
            continue
        end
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
        if width > 120
            push!(violations, Violation(path, line, :width, "line has $width characters (maximum 120)"))
        end
        indent = 0
        for c in text
            c == ' ' ? (indent += 1) : c == '\t' ? (indent += 4) : break
        end
        if indent > 16
            push!(violations, Violation(path, line, :indent, "indentation is $indent (maximum 16)"))
        end
    end
end

function check_definition!(violations, node, start, starts, counts, path)
    firstline = lineat(starts, start)
    lastline = lineat(starts, last(JuliaSyntax.byte_range(node)))
    count = counts[lastline] - (firstline == 1 ? 0 : counts[firstline - 1])
    if count > 20
        push!(violations, Violation(path, firstline, :length, "definition has $count meaningful lines (maximum 20)"))
    end
end

const TAIL_MESSAGE = "short circuit ends a body and the formatter rewrites it to `if`; write `return` instead"

function tail_branches(node)
    kind = nodekind(node)
    children = nodechildren(node)
    if isempty(children)
        return ()
    end
    if kind in ("block", "let", "catch", "else")
        return (last(children),)
    end
    if kind in ("if", "elseif")
        return children[2:end]
    end
    if !(kind == "try")
        return ()
    end
    haselse = any(child -> nodekind(child) == "else", children)
    return filter(child -> try_tail(child, haselse), children)
end

function try_tail(child, haselse)
    kind = nodekind(child)
    return kind in ("catch", "else") || (!haselse && kind == "block")
end

function check_tail!(violations, node, starts, path)
    if nodekind(node) in ("&&", "||")
        line = lineat(starts, first(JuliaSyntax.byte_range(node)))
        push!(violations, Violation(path, line, :tailshortcircuit, TAIL_MESSAGE))
        return
    end
    for branch in tail_branches(node)
        check_tail!(violations, branch, starts, path)
    end
end

const TAILIF_MESSAGE = "typed function ends in `if` without `else`; return the value explicitly"

function open_if(node)
    if !(nodekind(node) in ("if", "elseif"))
        return false
    end
    children = nodechildren(node)
    return length(children) == 2 || open_if(children[3])
end

function return_type(signature)
    while nodekind(signature) == "where"
        signature = first(nodechildren(signature))
    end
    return nodekind(signature) == "::" ? last(nodechildren(signature)) : nothing
end

function check_tail_if!(violations, node, starts, path)
    children = nodechildren(node)
    short = JuliaSyntax.has_flags(JuliaSyntax.head(node), JuliaSyntax.SHORT_FORM_FUNCTION_FLAG)
    if nodekind(node) != "function" || short || length(children) < 2
        return
    end
    type = return_type(first(children))
    body = nodechildren(last(children))
    if !isnothing(type) && string(type.val) != "Nothing" && !isempty(body) && open_if(last(body))
        line = lineat(starts, first(JuliaSyntax.byte_range(node)))
        push!(violations, Violation(path, line, :tailif, TAILIF_MESSAGE))
    end
end

function check_body_tail!(violations, node, starts, path)
    children = nodechildren(node)
    short = JuliaSyntax.has_flags(JuliaSyntax.head(node), JuliaSyntax.SHORT_FORM_FUNCTION_FLAG)
    if length(children) >= 2 && !short
        check_tail!(violations, last(children), starts, path)
    end
    return check_tail_if!(violations, node, starts, path)
end

const ACTION_KINDS = ("return", "break", "continue")
const ACTION_CALLS = ("throw", "error", "rethrow", "exit", "reject", "decline", "undeclared", "usage", "fail")
const ACTION_MESSAGE = "short circuit performs an action; write an explicit `if`"

function call_name(node)
    target = first(nodechildren(node))
    if nodekind(target) == "."
        target = last(nodechildren(target))
    end
    if nodekind(target) == "quote"
        target = first(nodechildren(target))
    end
    return string(target.val)
end

function is_action(node)
    kind = nodekind(node)
    if kind == "parens"
        return is_action(last(nodechildren(node)))
    end
    if kind in ACTION_KINDS || JuliaSyntax.is_prec_assignment(JuliaSyntax.kind(node))
        return true
    end
    if !(kind in ("call", "dotcall"))
        return false
    end
    name = call_name(node)
    return name in ACTION_CALLS || (name != "!" && endswith(name, "!"))
end

function check_action!(violations, node, starts, path)
    if is_action(last(nodechildren(node)))
        line = lineat(starts, first(JuliaSyntax.byte_range(node)))
        push!(violations, Violation(path, line, :actionshortcircuit, ACTION_MESSAGE))
    end
end

const VALUE_MESSAGE = "short circuit value is consumed; parenthesize so the formatter keeps it"
const VALUE_PARENTS = ("block", "toplevel", "parens", "&&", "||", "return", "->")

function legal_value_parent(parent, index)
    kind = nodekind(parent)
    count = length(nodechildren(parent))
    if kind in VALUE_PARENTS || (kind == "call" && string(first(nodechildren(parent)).val) == "!")
        return true
    elseif kind in ("if", "elseif")
        return index == 1
    elseif kind == "function"
        return JuliaSyntax.has_flags(JuliaSyntax.head(parent), JuliaSyntax.SHORT_FORM_FUNCTION_FLAG)
    end
    return kind != "kw" && JuliaSyntax.is_prec_assignment(JuliaSyntax.kind(parent)) && index == count
end

function paren_run(bytes, position, step, paren)
    count = 0
    while 1 <= position <= length(bytes)
        byte = bytes[position]
        if byte == paren
            count += 1
        elseif !(byte in UInt8.((' ', '\n', '\t', '\r')))
            break
        end
        position += step
    end
    return count
end

function own_parens(bytes, node, index)
    children = nodechildren(node)
    if !(nodekind(node) in ("call", "dotcall", "macrocall")) || length(children) != 2 || index != 2
        return 0
    end
    after = last(JuliaSyntax.byte_range(first(children))) + 1
    return (after <= length(bytes) && bytes[after] == UInt8('(')) ? 1 : 0
end

function parenthesized(bytes, node, child, index)
    range = JuliaSyntax.byte_range(child)
    opens = paren_run(bytes, first(range) - 1, -1, UInt8('('))
    closes = paren_run(bytes, last(range) + 1, 1, UInt8(')'))
    return min(opens, closes) > own_parens(bytes, node, index)
end

function bare_value(bytes, node, child, index)
    if !(nodekind(child) in ("&&", "||"))
        return false
    end
    return !legal_value_parent(node, index) && !parenthesized(bytes, node, child, index)
end

function value_start(bytes, child)
    position = first(JuliaSyntax.byte_range(child))
    while bytes[position] in UInt8.((' ', '\n', '\t', '\r'))
        position += 1
    end
    return position
end

function report_value!(violations, bytes, child, starts, path)
    line = lineat(starts, value_start(bytes, child))
    return push!(violations, Violation(path, line, :valueshortcircuit, VALUE_MESSAGE))
end

function check_keyword_values!(violations, node, bytes, starts, path)
    if !(nodekind(node) in ("call", "dotcall", "macrocall"))
        return
    end
    for argument in nodechildren(node)
        if nodekind(argument) == "=" && bare_keyword(bytes, argument)
            report_value!(violations, bytes, last(nodechildren(argument)), starts, path)
        end
    end
end

function bare_keyword(bytes, argument)
    value = last(nodechildren(argument))
    return nodekind(value) in ("&&", "||") && !parenthesized(bytes, argument, value, 2)
end

function check_value_children!(violations, node, bytes, starts, path)
    check_keyword_values!(violations, node, bytes, starts, path)
    for (index, child) in enumerate(nodechildren(node))
        if bare_value(bytes, node, child, index)
            report_value!(violations, bytes, child, starts, path)
        end
    end
end

function check_values!(violations, node, bytes, starts, path)
    check_value_children!(violations, node, bytes, starts, path)
    for child in nodechildren(node)
        check_values!(violations, child, bytes, starts, path)
    end
end

function visit!(violations, node, wrapper, starts, counts, path)
    kind = nodekind(node)
    firstbyte = first(JuliaSyntax.byte_range(node))
    start = wrapper == 0 ? firstbyte : wrapper
    if kind in ("function", "macro", "->", "do")
        check_definition!(violations, node, start, starts, counts, path)
        check_body_tail!(violations, node, starts, path)
    end
    if kind in ("&&", "||")
        check_action!(violations, node, starts, path)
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
        if !(error isa JuliaSyntax.ParseError)
            rethrow()
        end
        for diagnostic in error.diagnostics
            if !(diagnostic.level == :error)
                continue
            end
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
    if !(isnothing(tree))
        visit!(violations, tree, 0, starts, meaningful_lines(text, starts), filename)
        check_values!(violations, tree, codeunits(text), starts, filename)
    end
    return violations
end

function collect_files!(files, path)
    if isfile(path) && !islink(path)
        if endswith(path, ".jl")
            push!(files, path)
        end
    elseif isdir(path) && !islink(path)
        for entry in readdir(path; join = true)
            if !(startswith(basename(entry), "."))
                collect_files!(files, entry)
            end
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
        elseif basename(entry) in ("src", "bin", "bench", "test", "tools")
            collect_files!(files, entry)
        end
    end
    return check_files(files)
end

# Report invalid path arguments; true when any exist.
function reportinvalid(args)
    function isinvalid(path)
        return islink(path) || !(isdir(path) || (isfile(path) && endswith(path, ".jl")))
    end
    invalid = filter(isinvalid, args)
    for path in invalid
        println(stderr, "$path: invalid path")
    end
    return !(isempty(invalid))
end

function main(args)
    if isempty(args)
        violations = check_repository(dirname(@__DIR__))
    else
        files = String[]
        if reportinvalid(args)
            return 1
        end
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
