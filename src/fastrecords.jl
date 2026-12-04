# Match the compact layout produced by leanexport. A layout mismatch always
# goes back through the general JSON decoder, including reordered properties.
mutable struct Cursor{S<:AbstractString}
    text::S
    i::Int
end
@inline function eat!(c, token)
    c.i + sizeof(token) - 1 <= sizeof(c.text) || return false
    @inbounds for j in 1:sizeof(token)
        codeunit(c.text,c.i+j-1) == codeunit(token,j) || return false
    end
    c.i += sizeof(token)
    true
end
@inline function index!(c)::Int32
    while c.i <= sizeof(c.text) && codeunit(c.text,c.i) in (0x20,0x09,0x0d,0x0a)
        c.i += 1
    end
    start = c.i
    x = 0
    while c.i <= sizeof(c.text)
        d = Int(codeunit(c.text,c.i)) - 48
        0 <= d <= 9 || break
        x = 10x + d
        x < typemax(Int32) || reject("index too large")
        c.i += 1
    end
    c.i > start && (c.i == start+1 || codeunit(c.text,start) != 0x30) ||
        reject("invalid decimal index")
    Int32(x)
end

@inline function binder!(c,e,tag)
    eat!(c,"{\"binderInfo\":\"") || return nothing
    (eat!(c,"default") || eat!(c,"implicit") || eat!(c,"instImplicit") ||
        eat!(c,"strictImplicit")) || return nothing
    eat!(c,"\",\"body\":") || return nothing
    body = index!(c)
    eat!(c,",\"name\":") || return nothing
    binder = index!(c)
    eat!(c,",\"type\":") || return nothing
    dom = index!(c)
    eat!(c,"}") || return nothing
    name(e,binder)
    Node(tag,term(e,dom),term(e,body))
end
function fastname!(e,s,offset)
    c = Cursor(s,offset)
    id = index!(c)
    if eat!(c,",\"str\":{\"pre\":")
        parent = index!(c)
        eat!(c,",\"str\":\"") || return false
        start = c.i
        while c.i <= sizeof(c.text)
            byte = codeunit(c.text,c.i)
            byte == 0x22 && break
            (byte == 0x5c || byte < 0x20) && return false
            c.i += 1
        end
        stop = c.i
        eat!(c,"\"}}") && c.i > sizeof(c.text) || return false
        part = String(SubString(c.text,start,prevind(c.text,stop)))
        isvalid(part) || return false
        addname!(e,id,parent,part)
    elseif eat!(c,",\"num\":{\"i\":")
        # Numeric components can exceed the export index range.
        start = c.i
        while c.i <= sizeof(c.text) && 0x30 <= codeunit(c.text,c.i) <= 0x39
            c.i += 1
        end
        1 <= c.i-start <= 9 || return false
        c.i = start
        part = Int(index!(c))
        eat!(c,",\"pre\":") || return false
        parent = index!(c)
        eat!(c,"}}") && c.i > sizeof(c.text) || return false
        addname!(e,id,parent,part)
    else
        return false
    end
    true
end
function fastrecord!(e,s)
    c = Cursor(s,1)
    if eat!(c,"{\"app\":{\"arg\":")
        arg = index!(c)
        eat!(c,",\"fn\":") || return false
        fn = index!(c)
        eat!(c,"},\"ie\":") || return false
        id = index!(c)
        node = Node(App,term(e,fn),term(e,arg))
    elseif eat!(c,"{\"in\":")
        return fastname!(e,s,c.i)
    elseif eat!(c,"{\"forallE\":")
        node = binder!(c,e,Pi)
        isnothing(node) && return false
        eat!(c,",\"ie\":") || return false
        id = index!(c)
    elseif eat!(c,"{\"ie\":")
        id = index!(c)
        if eat!(c,",\"lam\":")
            node = binder!(c,e,Lam)
            isnothing(node) && return false
        elseif eat!(c,",\"sort\":")
            node = Node(SortTerm,level(e,index!(c)))
        else
            return false
        end
    elseif eat!(c,"{\"bvar\":")
        node = Node(Bound,index!(c))
        eat!(c,",\"ie\":") || return false
        id = index!(c)
    elseif eat!(c,"{\"const\":{\"name\":")
        raw = index!(c)
        eat!(c,",\"us\":[") || return false
        buf = e.levelbuf
        empty!(buf)
        if !eat!(c,"]")
            while true
                c.i <= sizeof(s) && 0x30 <= codeunit(s,c.i) <= 0x39 || return false
                push!(buf,level(e,index!(c)))
                eat!(c,"]") && break
                eat!(c,",") || return false
            end
        end
        eat!(c,"},\"ie\":") || return false
        id = index!(c)
        args = Int32(1)
        if !isempty(buf)
            args = get(e.argids,buf,Int32(0))
            if iszero(args)
                stored = copy(buf)
                push!(e.arguments,stored)
                args = Int32(length(e.arguments))
                e.argids[stored] = args
            end
        end
        node = Node(ConstTerm,name(e,raw),args)
    else
        return false
    end
    eat!(c,"}") && c.i > sizeof(s) || return false
    addnode!(e,id,node)
    true
end
