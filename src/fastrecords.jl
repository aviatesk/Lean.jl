# Match the compact layout produced by leanexport. A layout mismatch always
# goes back through the general JSON decoder, including reordered properties.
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
function fastname!(e::ExportEnv,s,offset)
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
function fastrecord!(e::ExportEnv,s)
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

# Parse the common compact application record directly in the input block.
# Any different layout, including a record crossing the block, uses the
# ordinary line reader.
@inline function compactindex!(c)::Int32
    s = c.text
    first = c.i
    n = sizeof(s)
    first <= n || return Int32(-1)
    digit = Int(@inbounds(codeunit(s,first))) - 48
    0 <= digit <= 9 || return Int32(-1)
    x = Int64(digit)
    i = first+1
    if Base.ENDIAN_BOM == 0x04030201 && i+6 <= n
        GC.@preserve s word = unsafe_load(Ptr{UInt64}(pointer(s,first)))
        # Detect eight ASCII digits and combine adjacent decimal places.
        if (word & 0xf0f0f0f0f0f0f0f0) == 0x3030303030303030 &&
           ((word+0x0606060606060606) & 0xf0f0f0f0f0f0f0f0) == 0x3030303030303030
            digits = word & 0x0f0f0f0f0f0f0f0f
            pairs = (digits*UInt64(10) + (digits >> 8)) & 0x00ff00ff00ff00ff
            quads = (pairs*UInt64(100) + (pairs >> 16)) & 0x0000ffff0000ffff
            x = Int64((quads & 0xffff)*UInt64(10000) + (quads >> 32))
            i += 7
        end
    end
    while i <= n
        digit = Int(@inbounds(codeunit(s,i))) - 48
        0 <= digit <= 9 || break
        x = 10x+digit
        x < typemax(Int32) || return Int32(-1)
        i += 1
    end
    i > first+1 && @inbounds(codeunit(s,first)) == 0x30 && return Int32(-1)
    c.i = i
    Int32(x)
end

@inline function fastapprecord!(e::ExportEnv,line,s,start)::Int
    start+2 <= sizeof(s) && @inbounds(codeunit(s,start+2)) == 0x61 || return 0
    c = Cursor(s,start)
    eat!(c,"{\"app\":{\"arg\":") || return 0
    arg = compactindex!(c)
    arg >= 0 && eat!(c,",\"fn\":") || return 0
    fn = compactindex!(c)
    fn >= 0 && eat!(c,"},\"ie\":") || return 0
    id = compactindex!(c)
    id >= 0 && eat!(c,"}") || return 0
    c.i <= sizeof(s) && @inbounds(codeunit(s,c.i)) == 0x0a || return 0
    line[] += 1
    if e.termids.firstgap == typemax(Int32) && id == length(e.nodes) && max(fn,arg) < id
        f,a = fn+Int32(1),arg+Int32(1)
        push!(e.nodes,applicationnode(e,f,a))
        applicationfacts!(e,f,a)
    else
        addnode!(e,id,Node(App,term(e,fn),term(e,arg)))
    end
    c.i+1
end
