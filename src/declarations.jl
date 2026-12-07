# Declaration checking. Ordinary declarations only extend the environment,
# so semantic caches persist across them until they grow large. Inductive
# and quotient groups install reduction rules. Their scratch store and
# tables are isolated from durable evaluation and emptied after each group.

# Steps one declaration may take before the checker declines it.
const DECLARATION_FUEL = 400_000_000
const ALPHA_ADAPTIVE_STEPS = 2_000_000
const ALPHA_PROBE_FUEL = ALPHA_ADAPTIVE_STEPS - 100_000
# Cached semantic objects retained before the caches are emptied.
const VALUE_RETENTION = 16_000_000

# Intern a list of parameters, copying it when it is new.
function enterparams!(e::ExportEnv, params::Vector{Int32})
    id = internlist!(e.parameterlists, e.parameterlistsbyid, params)
    e.params = e.parameterlistsbyid[id]
    e.paramsid = id
    return nothing
end
function retained(e::ExportEnv)::Int
    t = e.tables
    return t.spines.count +
           length(t.evals) +
           length(t.envs) +
           length(t.insts) +
           length(t.checked) +
           length(t.inferred) +
           length(t.verdicts)
end
# Durable values die together. Clear their caches before recycling handles.
function resetvalues!(e::ExportEnv)
    clear!(e.tables)
    clear!(e.store)
    return nothing
end
function startdeclaration!(e::ExportEnv)
    if retained(e) > VALUE_RETENTION
        resetvalues!(e)
    end
    e.fuel = ALPHA_ADAPTIVE_STEPS
    e.alpha = false
    e.itehead = 0
    e.probefuel = -1
    e.depth = 0
    truncate!(e.stack, 0)
    truncate!(e.exprstack, 0)
    return nothing
end
function checkdecl!(e::ExportEnv, kind, data, checkbody = true)
    startdeclaration!(e)
    if kind in ("inductive", "quot")
        return withscratch(installgroup!, e, kind, data)
    end
    if !(kind in ("def", "thm", "axiom", "opaque"))
        decline("unsupported declaration: $kind")
    end
    return checkconstant!(e, kind, data, checkbody)
end
# Compact records structurally guarantee a safe constant of their kind.
function checkdecl!(e::ExportEnv, kind::AbstractString, data::ConstantFields, checkbody = true)
    startdeclaration!(e)
    return checkconstantfields!(e, kind, data, checkbody)
end
function installgroup!(e::ExportEnv, kind, data)
    return kind == "inductive" ? inductive!(e, data) : quotient!(e, data)
end
function withscratch(f, e::ExportEnv, args...)
    tables, store = e.tables, e.store
    e.tables, e.store = e.scratch, e.scratchstore
    try
        f(e, args...)
    finally
        recycle!(e.scratch)
        clear!(e.scratchstore)
        e.tables, e.store = tables, store
    end
end

function inputparams(e::ExportEnv, data::Dict{String, Any})
    return names(e, data["levelParams"])
end
# The parameter names of a compact record, in a buffer valid until the next call.
function inputparams(e::ExportEnv, data::ConstantFields)
    buf = e.parambuf
    empty!(buf)
    for i in 1:(data.nparams)
        push!(buf, name(e, data.params[i]))
    end
    return buf
end
function declname(data)
    return data["name"]
end
function declname(data::ConstantFields)
    return data.name
end
function decltype(data)
    return data["type"]
end
function decltype(data::ConstantFields)
    return data.type
end
function declvalue(data)
    return data["value"]
end
function declvalue(data::ConstantFields)
    return data.value
end

# Unsafe and partial declarations are not checked. Their names are recorded so that safe declarations
# using them are rejected, and the export is declined at its end unless a rejection comes first.
function unsafedecl(::Any, ::Any)
    return false
end
function unsafedecl(kind, data::AbstractDict)
    if !(kind in ("def", "thm", "axiom", "opaque"))
        return false
    end
    return get(data, "isUnsafe", false) != false || get(data, "safety", "safe") != "safe"
end
# Whether a constant of this name was already declared, safely or not.
function taken(e::ExportEnv, id::Integer)
    return haskey(e.declarations, id) || id in e.unsafenames
end
function deferunsafe!(e::ExportEnv, data)
    id = freshname(e, data)
    push!(e.unsafenames, id)
    e.deferred = "unsafe or partial declaration"
    return nothing
end
function checkconstant!(e::ExportEnv, kind, data, checkbody)
    return checkconstantfields!(e, kind, data, checkbody)
end
function freshname(e::ExportEnv, data)
    id = name(e, declname(data))
    if !(id != 1 && !taken(e, id))
        reject("duplicate or anonymous declaration")
    end
    return id
end
# Reject a constant that is missing, noting when it belongs to an unsafe declaration.
function undeclared(e::ExportEnv, id::Int32)
    if id in e.unsafenames
        reject("safe declaration uses unsafe or partial constant $id")
    end
    return reject("undeclared constant $id")
end
function entercheckedparams!(e::ExportEnv, data)
    params = inputparams(e, data)
    if !(allunique(params) && !(1 in params))
        reject("invalid universe parameters")
    end
    return enterparams!(e, params)
end
function checkconstantfields!(e::ExportEnv, kind, data, checkbody)
    id = freshname(e, data)
    entercheckedparams!(e, data)
    ty = term(e, decltype(data))
    level = sortof(e, ty, EMPTY, IDSUB, true)
    if kind == "thm" && !ueq(e.universes, level, ZERO)
        reject("theorem type is not a proposition")
    end
    body = kind == "axiom" ? Int32(0) : term(e, declvalue(data))
    if (checkbody || kind == "def") && body != 0
        checkvalue(e, body, ty)
    end
    e.declarations[id] = Declaration(e.paramsid, ty, kind == "def" ? body : Int32(0), hintheight(data))
    if kind == "def"
        certifyop!(e, id)
    end
    return nothing
end
# Matching lambda and Pi domains were already checked with the declaration
# type. Check their bodies under the same canonical locals.
function checkvalue(e::ExportEnv, body::Int32, ty::Int32)
    depth = e.depth
    checkvaluein(e, body, ty)
    e.depth = depth
    return nothing
end
function checkvaluein(e::ExportEnv, body::Int32, ty::Int32)
    env = EMPTY
    while true
        b, t = e.nodes[body], e.nodes[ty]
        if !(b.tag == Lam && t.tag == Pi && b.a == t.a)
            break
        end
        tick!(e)
        dom = evaluate(e, b.a, env, IDSUB)
        x = binderlocal(e, dom)
        e.depth += 1
        env = pushenv(e, env, x)
        body, ty = b.b, t.b
    end
    actual = infer(e, body, env, IDSUB, true)
    if !defeq(e, actual, evaluate(e, ty, env, IDSUB))
        reject("type mismatch at expression $(body-1)")
    end
    return nothing
end
function hintheight(data)::Int
    hint = get(data, "hints", "opaque")
    if hint isa AbstractDict
        return Int(nat(hint["regular"])) + 1
    end
    return hint == "abbrev" ? typemax(Int) : 0
end
hintheight(data::ConstantFields)::Int = data.hint

# Deep terms recurse deeply; run the checker on a task with a large stack.
const CHECKER_STACK = 1 << 30
function onlargestack(f)
    task = Task(f, CHECKER_STACK)
    schedule(task)
    try
        fetch(task)
    catch err
        if !(err isa TaskFailedException)
            rethrow()
        end
        cause = err.task.exception
        if cause isa StackOverflowError
            decline("stack limit")
        end
        throw(cause)
    end
end
