# Julia infers mutually recursive methods as one cycle, and its inliner does not inline a callee
# that belongs to the caller's own cycle, not even an `@inline` one. Evaluation, inference and
# conversion call each other, so their small dispatching helpers would stay out-of-line calls.
# `@cycleinline` defines a function as `@inline` and also a macro of the same name whose
# expansion is the function body with the parameters bound to the arguments: `@f(x)` is `f(x)`
# inlined. Bodies may not call themselves.

# Name, parameter names, parameter types, result type and body of a function definition.
function inlineparts(def)
    sig, body = def.args
    rettype = nothing
    if sig.head === :(::)
        sig, rettype = sig.args
    end
    params = map(p -> p isa Expr ? p.args[1] : p, sig.args[2:end])
    types = map(p -> p isa Expr ? p.args[2] : nothing, sig.args[2:end])
    return sig.args[1], params, types, rettype, body
end

# `ex` with every `return x` replaced by an assignment to `result` and a jump to `done`.
function leavewith(ex, result, done)
    if !(ex isa Expr)
        return ex
    end
    if ex.head in (:function, :->, :macro)
        return ex
    end
    if ex.head === :return
        value = isempty(ex.args) ? nothing : leavewith(ex.args[1], result, done)
        return Expr(:block, :($result = $value), Expr(:symbolicgoto, done))
    end
    return Expr(ex.head, map(a -> leavewith(a, result, done), ex.args)...)
end

# The expansion of a call: `body` run with its parameters bound to the call-site expressions `args`.
function inlinebody(params, types, rettype, body, args)
    temps = [gensym(:arg) for _ in args]
    result, done = gensym(:result), gensym(:done)
    bound = [:(local $t = $(esc(a))) for (t, a) in zip(temps, args)]
    typed = [ty === nothing ? t : :($t::$ty) for (t, ty) in zip(temps, types)]
    locals = [:(local $p = $v) for (p, v) in zip(params, typed)]
    value = rettype === nothing ? result : :($result::$rettype)
    run = :($result = $(leavewith(body, result, done)))
    steps = [bound; locals; :(local $result); run; Expr(:symboliclabel, done); value]
    return Expr(:let, Expr(:block), Expr(:block, steps...))
end

macro cycleinline(def)
    name, params, types, rettype, body = inlineparts(def)
    args = [Symbol(:arg, i) for i in eachindex(params)]
    parts = (QuoteNode(params), QuoteNode(types), QuoteNode(rettype), QuoteNode(body))
    expansion = Expr(:call, GlobalRef(@__MODULE__, :inlinebody), parts..., Expr(:vect, args...))
    expander = Expr(:macro, Expr(:call, name, args...), Expr(:block, expansion))
    return esc(Expr(:block, :(@inline $def), expander))
end
