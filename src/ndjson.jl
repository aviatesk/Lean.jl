function nat(x)::Int32
    x isa Integer && !(x isa Bool) && 0 <= x < typemax(Int32) || reject("invalid index")
    Int32(x)
end
function ref(table, ids, x)::Int32
    key = nat(x)
    if key >= ids.firstgap
        i = get(ids.sparse,key,Int32(0))
        i != 0 || reject("unknown export ID $key")
        return i
    end
    i = key + Int32(1)
    i <= length(table) || reject("out-of-range reference $key")
    i
end
name(e::ExportEnv, x) = e.names[ref(e.names,e.nameids,x)]
level(e::ExportEnv, x) = e.levels[ref(e.levels,e.levelids,x)]
term(e::ExportEnv, x) = ref(e.nodes,e.termids,x)
names(e::ExportEnv, xs) = Int32[name(e, x) for x in xs]

function appendid!(items, ids, raw, value)
    key = nat(raw)
    if ids.firstgap != typemax(Int32) || key != length(items)
        if ids.firstgap == typemax(Int32)
            ids.firstgap = Int32(length(items))
        end
        key >= ids.firstgap && !haskey(ids.sparse,key) || reject("duplicate export ID $key")
        ids.sparse[key] = Int32(length(items)+1)
    end
    push!(items,value)
end
# After crossing a binder, index 64 becomes index 63. The depth records
# whether that untracked bit could be present.
underbinder(body::ExprFacts) = (body.mask >> 1) | (UInt64(body.support > 64) << 63)

@inline function applicationnode(e::ExportEnv,fn,arg)
    operand = e.nodes[arg]
    # Bound operands carry a one-based index directly into the context.
    bound = operand.tag == Bound ? operand.a+Int32(1) : Int32(0)
    Node(App,fn,arg,bound)
end

@inline function applicationfacts!(e::ExportEnv,fn,arg)
    f,a = use!(e,fn), use!(e,arg)
    appdepth = min(255,1 + max(f.appdepth,a.appdepth))
    support = max(f.support,a.support)
    mask = f.mask | a.mask
    dependent = f.leveldependent | a.leveldependent
    push!(e.facts,ExprFacts(mask,support,0,appdepth,dependent))
end

function addnode!(e::ExportEnv,id,n)
    if n.tag == App
        appendid!(e.nodes,e.termids,id,applicationnode(e,n.a,n.b))
        applicationfacts!(e,n.a,n.b)
        return
    end
    appendid!(e.nodes,e.termids,id,n)
    depth = Int32(0)
    bits = UInt64(0)
    dependent = false
    if n.tag in (Lam,Pi)
        domain, body = use!(e,n.a), use!(e,n.b)
        depth = max(domain.support,body.support-Int32(1))
        bits = domain.mask | underbinder(body)
        dependent = domain.leveldependent | body.leveldependent
    elseif n.tag == LetTerm
        ty, value, body = use!(e,n.a), use!(e,n.b), use!(e,n.c)
        depth = max(ty.support,value.support,body.support-Int32(1))
        bits = ty.mask | value.mask | underbinder(body)
        dependent = ty.leveldependent | value.leveldependent | body.leveldependent
    elseif n.tag in (Proj,Annot)
        child = use!(e,n.tag == Proj ? n.c : n.a)
        depth, bits, dependent = child.support, child.mask, child.leveldependent
    elseif n.tag == Bound
        depth = n.a+Int32(1)
        bits = UInt64(1) << n.a
    elseif n.tag == ConstTerm
        dependent = any(i->e.universes.hasparams[i],e.arguments[n.b])
    elseif n.tag == SortTerm
        dependent = e.universes.hasparams[n.a]
    end
    push!(e.facts,ExprFacts(bits,depth,0,0,dependent))
end
function use!(e::ExportEnv,i)
    f = e.facts[i]
    if f.uses < 2
        e.facts[i] = ExprFacts(f.mask,f.support,f.uses+0x01,f.appdepth,f.leveldependent)
    end
    f
end
function decodeexpr(e::ExportEnv, r)
    if haskey(r, "app")
        d = r["app"]
        Node(App, term(e, d["fn"]), term(e, d["arg"]))
    elseif haskey(r, "const")
        d = r["const"]
        us = Int32[level(e,x) for x in d["us"]]
        i = get!(e.argids, us) do
            push!(e.arguments, us)
            Int32(length(e.arguments))
        end
        Node(ConstTerm, name(e, d["name"]), i)
    elseif haskey(r, "forallE") || haskey(r, "lam")
        pi = haskey(r, "forallE")
        d = r[pi ? "forallE" : "lam"]
        name(e, d["name"])
        Node(pi ? Pi : Lam, term(e, d["type"]), term(e, d["body"]))
    elseif haskey(r, "bvar")
        Node(Bound, nat(r["bvar"]))
    elseif haskey(r, "sort")
        Node(SortTerm, level(e, r["sort"]))
    elseif haskey(r, "letE")
        d = r["letE"]
        name(e, d["name"])
        Node(LetTerm, term(e,d["type"]), term(e,d["value"]), term(e,d["body"]))
    elseif haskey(r, "proj")
        d = r["proj"]
        Node(Proj, name(e,d["typeName"]), nat(d["idx"]), term(e,d["struct"]))
    elseif haskey(r, "natVal") || haskey(r, "strVal")
        num = haskey(r, "natVal")
        push!(e.literals, r[num ? "natVal" : "strVal"])
        Node(num ? NatLit : StrLit, length(e.literals))
    elseif haskey(r, "mdata")
        Node(Annot, term(e,r["mdata"]["expr"]))
    else
        decline("unknown expression")
    end
end
function addname!(e::ExportEnv,raw,parent,part)
    key = (name(e,parent),part)
    id = get!(e.parts,key,Int32(length(e.names)+1))
    appendid!(e.names,e.nameids,raw,id)
    push!(e.components,key)
    push!(e.proofargs,0)
end
function record!(f, e, r)
    if haskey(r, "ie")
        addnode!(e,r["ie"],decodeexpr(e,r))
    elseif haskey(r, "in")
        numeric = haskey(r, "num")
        d = r[numeric ? "num" : "str"]
        part = numeric ? d["i"]::Int : d["str"]::String
        numeric && part < 0 && reject("negative name component")
        addname!(e,r["in"],d["pre"],part)
    elseif haskey(r, "il")
        u = if haskey(r, "succ")
            universe!(e.universes, LSucc, level(e,r["succ"]))
        elseif haskey(r, "param")
            universe!(e.universes, LParam, name(e,r["param"]))
        else
            mx = haskey(r, "max")
            a, b = r[mx ? "max" : "imax"]
            universe!(e.universes, mx ? LMax : LIMax, level(e,a), level(e,b))
        end
        appendid!(e.levels,e.levelids,r["il"],u)
    else
        length(r) == 1 || reject("ambiguous declaration")
        kind = first(keys(r))
        f(e, kind, r[kind])
    end
end

# Let libc dispatch the newline search to its CPU-specific SIMD implementation.
@inline function findnewline(chunk,start)
    GC.@preserve chunk begin
        ptr = pointer(chunk,start)
        found = ccall(:memchr,Ptr{UInt8},(Ptr{UInt8},Cint,Csize_t),
                      ptr,10,sizeof(chunk)-start+1)
        found == C_NULL ? 0 : start + Int(found-ptr)
    end
end
skipcompact(_,_) = 0
# A record can cross any number of blocks, including inside a UTF-8 codepoint.
function eachrecord(f, io, newline::F=findnewline, compact::G=skipcompact) where {F,G}
    carry = IOBuffer()
    while !eof(io)
        chunk = if io isa IOStream
            # String takes ownership of this buffer after readbytes! fills it.
            buf = Base.StringVector(1 << 20)
            n = readbytes!(io,buf)
            String(resize!(buf,n))
        else
            String(read(io,1 << 20))
        end
        start = 1
        while start <= sizeof(chunk)
            if position(carry) == 0
                after = compact(chunk,start)
                if after != 0
                    start = after
                    continue
                end
            end
            stop = newline(chunk,start)
            if stop == 0
                write(carry, @view codeunits(chunk)[start:end])
                break
            elseif position(carry) > 0
                write(carry, @view codeunits(chunk)[start:stop-1])
                f(String(take!(carry)))
            else
                f(SubString(chunk,start,prevind(chunk,stop)))
            end
            start = stop+1
        end
    end
    position(carry) > 0 && f(String(take!(carry)))
    nothing
end

function exportobject(value)
    value isa Dict{String,Any} || reject("expected a JSON object")
    return value
end

function readexport(f, io::IO, newline::F=findnewline) where F
    size = if io isa IOStream
        info = stat(io)
        isfile(info) ? info.size - position(io) : 0
    elseif io isa IOBuffer
        bytesavailable(io)
    else
        0
    end
    large = size > 1 << 30
    e = large ? ExportEnv(
        applications=fill(nothing,131072),
        valuedomains=ValueTypes(65536),
        openvalues=CaptureCache(32768),
        openthunks=CaptureCache(32768),
        opentypes=CaptureCache(32768),
    ) : ExportEnv()
    eof(io) && reject("empty export")
    line = Ref(1)
    try
        header = exportobject(readjson(readline(io)))
        meta = exportobject(header["meta"])
        format = exportobject(meta["format"])
        format["version"] == "3.1.0" || decline("unsupported export version")
        # Large file imports benefit from reserving the parallel expression
        # arrays up front. Bound the reservation even for sparse input.
        cap = large && io isa IOStream ? 1 << 27 : 1 << 23
        hint = clamp(size ÷ 56,0,cap)
        for array in (e.nodes,e.facts)
            sizehint!(array,hint)
        end
        compact = (chunk,start) -> fastapprecord!(e,line,chunk,start)
        eachrecord(io,newline,compact) do s
            line[] += 1
            fastrecord!(e, s) || record!(f, e, exportobject(readjson(s)))
        end
    catch err
        err isa Verdict && throw(Verdict(err.code, "line $(line[]): $(err.message)"))
        err isa Union{KeyError,ArgumentError,TypeError,InexactError,BoundsError} &&
            reject("line $(line[]): malformed export ($(sprint(showerror,err)))")
        rethrow()
    end
    e
end
