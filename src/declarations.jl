# Declaration checking. Ordinary declarations only extend the environment,
# so semantic caches persist across them until they grow large. Inductive
# and quotient groups install reduction rules. Their scratch store and
# tables are isolated from durable evaluation and emptied after each group.

# Steps one declaration may take before the checker declines it.
const DECLARATION_FUEL = 400_000_000
# Cached semantic objects retained before the caches are emptied.
const VALUE_RETENTION = 16_000_000

# Intern a list of parameters, copying it when it is new.
function enterparams!(e::ExportEnv, params::Vector{Int32})
    id = internlist!(e.parameterlists, e.parameterlistsbyid, params)
    e.params = e.parameterlistsbyid[id]
    e.paramsid = id
    nothing
end
function retained(e::ExportEnv)::Int
    t = e.tables
    t.spines.count + length(t.evals) + length(t.envs) + length(t.insts) +
    length(t.checked) + length(t.inferred) + length(t.verdicts)
end
# Durable values die together. Clear their caches before recycling handles.
function resetvalues!(e::ExportEnv)
    clear!(e.tables)
    clear!(e.store)
    nothing
end
function startdeclaration!(e::ExportEnv)
    retained(e) > VALUE_RETENTION && resetvalues!(e)
    e.fuel = DECLARATION_FUEL
    e.probefuel = -1
    e.depth = 0
    truncate!(e.stack, 0)
    truncate!(e.exprstack, 0)
    nothing
end
function checkdecl!(e::ExportEnv, kind, data, checkbody = true)
    startdeclaration!(e)
    kind in ("inductive", "quot") && return withscratch(installgroup!, e, kind, data)
    kind in ("def", "thm", "axiom", "opaque") || decline("unsupported declaration: $kind")
    checkconstant!(e, kind, data, checkbody)
end
# Compact records structurally guarantee a safe constant of their kind.
function checkdecl!(e::ExportEnv, kind::AbstractString, data::ConstantFields, checkbody = true)
    startdeclaration!(e)
    checkconstantfields!(e, kind, data, checkbody)
end
installgroup!(e::ExportEnv, kind, data) = kind == "inductive" ? inductive!(e, data) : quotient!(e, data)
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

inputparams(e::ExportEnv, data::Dict{String,Any}) = names(e, data["levelParams"])
# The parameter names of a compact record, in a buffer valid until the next call.
function inputparams(e::ExportEnv, data::ConstantFields)
    buf = e.parambuf
    empty!(buf)
    for i = 1:data.nparams
        push!(buf, name(e, data.params[i]))
    end
    buf
end
declname(data) = data["name"]
declname(data::ConstantFields) = data.name
decltype(data) = data["type"]
decltype(data::ConstantFields) = data.type
declvalue(data) = data["value"]
declvalue(data::ConstantFields) = data.value

# Unsafe and partial declarations are not checked. Their names are recorded so that safe declarations
# using them are rejected, and the export is declined at its end unless a rejection comes first.
unsafedecl(::Any, ::Any) = false
function unsafedecl(kind, data::AbstractDict)
    kind in ("def", "thm", "axiom", "opaque") || return false
    get(data, "isUnsafe", false) != false || get(data, "safety", "safe") != "safe"
end
# Whether a constant of this name was already declared, safely or not.
taken(e::ExportEnv, id::Integer) = haskey(e.declarations, id) || id in e.unsafenames
function deferunsafe!(e::ExportEnv, data)
    id = name(e, declname(data))
    id != 1 && !taken(e, id) || reject("duplicate or anonymous declaration")
    push!(e.unsafenames, id)
    e.deferred = "unsafe or partial declaration"
    nothing
end
checkconstant!(e::ExportEnv, kind, data, checkbody) = checkconstantfields!(e, kind, data, checkbody)
# Reject a constant that is missing, noting when it belongs to an unsafe declaration.
function undeclared(e::ExportEnv, id::Int32)
    id in e.unsafenames && reject("safe declaration uses unsafe or partial constant $id")
    reject("undeclared constant $id")
end
function checkconstantfields!(e::ExportEnv, kind, data, checkbody)
    id = name(e, declname(data))
    id != 1 && !taken(e, id) || reject("duplicate or anonymous declaration")
    params = inputparams(e, data)
    allunique(params) && !(1 in params) || reject("invalid universe parameters")
    enterparams!(e, params)
    ty = term(e, decltype(data))
    level = sortof(e, ty, EMPTY, IDSUB, true)
    kind == "thm" && !ueq(e.universes, level, ZERO) && reject("theorem type is not a proposition")
    body = kind == "axiom" ? Int32(0) : term(e, declvalue(data))
    (checkbody || kind == "def") && body != 0 && checkvalue(e, body, ty)
    e.declarations[id] = Declaration(e.paramsid, ty, kind == "def" ? body : Int32(0), hintheight(data))
    kind == "def" && certifyop!(e, id)
    nothing
end
# Matching lambda and Pi domains were already checked with the declaration
# type. Check their bodies under the same canonical locals.
function checkvalue(e::ExportEnv, body::Int32, ty::Int32)
    depth = e.depth
    checkvaluein(e, body, ty)
    e.depth = depth
    nothing
end
function checkvaluein(e::ExportEnv, body::Int32, ty::Int32)
    env = EMPTY
    while true
        b, t = e.nodes[body], e.nodes[ty]
        b.tag == Lam && t.tag == Pi && b.a == t.a || break
        tick!(e)
        dom = evaluate(e, b.a, env, IDSUB)
        x = binderlocal(e, dom)
        e.depth += 1
        env = pushenv(e, env, x)
        body, ty = b.b, t.b
    end
    actual = infer(e, body, env, IDSUB, true)
    defeq(e, actual, evaluate(e, ty, env, IDSUB)) || reject("type mismatch at expression $(body-1)")
end
function hintheight(data)::Int
    hint = get(data, "hints", "opaque")
    hint isa AbstractDict && return Int(nat(hint["regular"])) + 1
    hint == "abbrev" ? typemax(Int) : 0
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
        err isa TaskFailedException || rethrow()
        cause = err.task.exception
        cause isa StackOverflowError && decline("stack limit")
        throw(cause)
    end
end
