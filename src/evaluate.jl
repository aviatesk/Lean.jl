# Evaluation to semantic values. Arguments are evaluated eagerly. Most
# terms are memoized by expression, universe substitution and environment.
# Open applications keep the last result and reuse it in agreeing scopes.

# A lexical scope for callers that evaluate whole declarations.
# Substitutions are passed by identifier; 1 is the identity.
struct Scope
    env::Env
    sub::Int32
end
const IDSUB = Int32(1)
scope(e::ExportEnv,params::Int32,levels::Int32) = Scope(EMPTY,substitution(e,params,levels))
evaluate(e::ExportEnv,id::Integer,s::Scope)::Value = @evaluate(e,Int32(id),s.env,s.sub)

# The interned identifier of a universe argument list. The list is copied
# when first interned, so callers may pass a scratch buffer.
levelsid(e::ExportEnv,levels::Vector{Int32})::Int32 = internlist!(e.argids,e.arguments,levels)
levellist(e::ExportEnv,id::Int32)::Vector{Int32} = @inbounds e.arguments[id]
# Both list identifiers are permanent; a cached identity is as exact as a
# nonidentity substitution and avoids repeatedly inspecting parameter levels.
@inline function substitution(e::ExportEnv,params::Int32,levels::Int32)::Int32
    params == 1 && levels == 1 && return IDSUB
    key = nodeword(params,levels)
    h = scopehash(key)
    known = memoget(e.substitutions,key,h)
    iszero(known) || return known % Int32
    newsubstitution(e,params,levels,key,h)
end
@noinline function newsubstitution(e::ExportEnv,p::Int32,l::Int32,key::UInt64,h::UInt64)::Int32
    params = @inbounds e.parameterlistsbyid[p]
    levels = levellist(e,l)
    length(params) == length(levels) || reject("universe arity mismatch")
    if all(i->levels[i] == universe!(e.universes,LParam,params[i]),eachindex(params))
        id = IDSUB
    else
        id = Int32(length(e.substs)+1)
        push!(e.substs,Subst(params,levels))
    end
    memoput!(e.substitutions,key,h,UInt64(id)) && grow!(e.substitutions)
    id
end
# Parameters missing from the substitution denote themselves.
function instantiate(u::Universes,id::Int32,sub::Subst)::Int32
    u.hasparams[id] || return id
    n = u.nodes[id]
    if n.tag == LParam
        i = findfirst(==(n.a),sub.params)
        return isnothing(i) ? id : sub.levels[i]
    end
    a = instantiate(u,n.a,sub)
    b = n.tag == LSucc ? Int32(0) : instantiate(u,n.b,sub)
    universe!(u,n.tag,a,b)
end
# The interned universe argument list `levels` after substitution.
# Instantiations are memoized: level lists and substitutions are permanent.
function instantiate(e::ExportEnv,levels::Int32,sub::Int32)::Int32
    sub == IDSUB && return levels
    key = (nodeword(levels,sub),UInt32(0))
    h = keyhash(key)
    known = memoget(e.levelinsts,key,h)
    iszero(known) || return known % Int32
    r = instantiatelist(e,levels,sub)
    memoput!(e.levelinsts,key,h,r % UInt32) && grow!(e.levelinsts)
    r
end
function instantiatelist(e::ExportEnv,levels::Int32,sub::Int32)::Int32
    list = levellist(e,levels)
    any(l->e.universes.hasparams[l],list) || return levels
    s = e.substs[sub]
    buf = e.levelbuf
    empty!(buf)
    for l in list
        push!(buf,instantiate(e.universes,l,s))
    end
    levelsid(e,buf)
end
# The level `level` after substitution `sub`.
instantiatelevel(e::ExportEnv,level::Int32,sub::Int32)::Int32 =
    sub == IDSUB ? level : instantiate(e.universes,level,e.substs[sub])

function mksort(e::ExportEnv,level::Int32)::Value
    key = UInt64(reinterpret(UInt32,level))
    h = scopehash(key)
    known = getvalue(e,Val(:sorts),key,h)
    isnone(known) || return known
    putvalue!(e,Val(:sorts),key,h,newvalue!(e,Rec(KSORT,false,level)))
end
function mknat(e::ExportEnv,n::Union{UInt64,BigInt})::Value
    n isa BigInt && return n <= typemax(UInt64) ? mknat(e,UInt64(n)) : mkbignat(e,n)
    h = scopehash(n)
    known = getvalue(e,Val(:nats),n,h)
    isnone(known) || return known
    r = Rec(KNAT,false,reinterpret(Int32,UInt32(n >> 32)),reinterpret(Int32,UInt32(n & 0xffffffff)))
    putvalue!(e,Val(:nats),n,h,newvalue!(e,r))
end
function mkbignat(e::ExportEnv,n::BigInt)::Value
    push!(e.store.bignats,n)
    newvalue!(e,Rec(KBIGNAT,false,length(e.store.bignats)))
end
function mkconst(e::ExportEnv,name::Int32,levels::Int32)::Value
    key = nodeword(name,levels)
    h = scopehash(key)
    known = getvalue(e,Val(:consts),key,h)
    isnone(known) || return known
    newconst(e,name,levels,key,h)
end
@noinline newconst(e::ExportEnv,name::Int32,levels::Int32,key::UInt64,h::UInt64)::Value =
    putvalue!(e,Val(:consts),key,h,newvalue!(e,Rec(KCONST,false,name,levels)))
mkconst(e::ExportEnv,name::Integer,levels::Vector{Int32}) = mkconst(e,Int32(name),levelsid(e,levels))
# A fresh local, distinct from every other value.
mkvar(e::ExportEnv,depth::Integer,ty::Value)::Value = newvalue!(e,Rec(KVAR,true,depth,ordinal(ty)))
mkstring(e::ExportEnv,literal::Int32)::Value = newvalue!(e,Rec(KSTR,false,literal))
function mkbinder(e::ExportEnv,pi::Bool,typed::Bool,body::Int32,dom::Value,env::Env,sub::Int32)::Value
    open = isopen(e,dom) || isopen(e,env)
    newvalue!(e,Rec(KBINDER,open,pi,typed,body,ordinal(dom),ordinal(env),sub))
end

# A projection of a constructor application selects the field directly.
function mkproj(e::ExportEnv,name::Int32,index::Int32,source::Value)::Value
    field = ctorfield(e,name,index,source)
    isnone(field) || return field
    key = ProjKey(source,name,index)
    h = keyhash(key)
    known = getvalue(e,Val(:projs),key,h)
    isnone(known) || return known
    v = newvalue!(e,Rec(KPROJ,isopen(e,source),name,index,ordinal(source)))
    putvalue!(e,Val(:projs),key,h,v)
end
function ctorfield(e::ExportEnv,name::Int32,index::Int32,v::Value)::Value
    isapp(e,v) || return NONE
    head = apphead(e,v)
    isconst(e,head) || return NONE
    st = get(e.structures,name,nothing)
    isnothing(st) && return NONE
    constname(e,head) == st.ctor || return NONE
    i = st.nparams+index+1
    i <= nargs(e,v) ? argument(e,v,i) : NONE
end

function pushenv(e::ExportEnv,env::Env,v::Value)::Env
    key = nodeword(ordinal(v),ordinal(env))
    known,slot = pairlookup(e.tables.envs,key)
    iszero(known) || return Env(known)
    newenv(e,env,v,key,slot)
end
@noinline function newenv(e::ExportEnv,env::Env,v::Value,key::UInt64,slot::Int)::Env
    tail = isempty(env) ? EMPTY_ENV_REC : envrec(e,env)
    sizeopen = tail.sizeopen+Int32(1)
    sizeopen >= 0 && isopen(e,v) && (sizeopen |= typemin(Int32))
    node = newenv!(e,EnvRec(v,env,tail.tail,sizeopen))
    pairinsert!(e.tables.envs,key,slot,word(node) % UInt32) && growtable!(e,Val(:envs))
    node
end
# Keep only the slots expression `id` reads, so closures that agree on them
# share one environment. Unread slots below the deepest read hold UNUSED.
function trim(e::ExportEnv,env::Env,id::Int32)::Env
    f = @inbounds e.facts[id]
    f.support == 0 && return EMPTY
    isempty(env) && reject("free de Bruijn index")
    f.support > 64 && return env
    # A complete mask is one run of ones starting at slot zero, including all 64 bits.
    iszero(f.mask & (f.mask + UInt64(1))) && envsize(e,env) == f.support && return env
    trimmed(e,env,f.mask)
end
# `env` restricted to the slots named by `mask`, whose highest bit is the
# deepest slot read. Each suffix is memoized, so siblings share their tails.
function trimmed(e::ExportEnv,env::Env,mask::UInt64)::Env
    node = envrec(e,env)
    rest = mask >> 1
    if rest == 0
        isodd(mask) && isempty(node.tail) && return env
        return pushenv(e,EMPTY,isodd(mask) ? node.head : UNUSED)
    end
    key = TrimKey(env,mask)
    h = keyhash(key)
    known = getenv(e,Val(:trims),key,h)
    isempty(known) || return known
    isempty(node.tail) && reject("free de Bruijn index")
    inner = trimmed(e,node.tail,rest)
    r = inner == node.tail && isodd(mask) ? env : pushenv(e,inner,isodd(mask) ? node.head : UNUSED)
    putenv!(e,Val(:trims),key,h,r)
end

# Constant nodes are closed but may depend on the universe substitution.
@inline function evalconsthead(e::ExportEnv,id::Int32,n::Node,sub::Int32)::Value
    s = leveldependent(n) ? sub : IDSUB
    key = ClosedKey(id,s)
    h = keyhash(key)
    known = getvalue(e,Val(:evals),key,h)
    isnone(known) || return known
    tick!(e)
    putvalue!(e,Val(:evals),key,h,mkconst(e,n.a,instantiate(e,n.b,s)))
end
# The memo key of expression `id` in a scope, and its hash. A closed
# expression ignores the environment; a level-independent one ignores the
# substitution.
@inline function evalkey(n::Node,id::Int32,env::Env,sub::Int32)
    s = leveldependent(n) ? sub : IDSUB
    closed = isclosed(n)
    closed || !isempty(env) || reject("free de Bruijn index")
    key = closed ? ClosedKey(id,s) : EnvKey(id,s,env)
    key,keyhash(key)
end
# `env` and `sub` are already normalized for this expression's support.
@noinline function evalmiss(e::ExportEnv,id::Int32,env::Env,sub::Int32,key::Key,h::UInt64)::Value
    n = @inbounds e.nodes[id]
    isclosed(n) || !isempty(env) || reject("free de Bruijn index")
    v = evalnode(e,id,n,env,sub)
    putvalue!(e,Val(:evals),key,h,v)
end

# An open application remembers its last scope and value. A scope that
# agrees with that one on every slot the application reads has its value.
function evalopen(e::ExportEnv,id::Int32,env::Env,sub::Int32)::Value
    key = nodeword(id,sub)
    h = scopehash(key)
    last = memoget(table(e,Val(:agrees)),key,h)
    previous = Env(last >> 32)
    if !iszero(last)
        previous == env && return Value(last % UInt32)
        f = @inbounds e.facts[id]
        f.support <= 64 && agree(e,previous,env,f.mask) && return Value(last % UInt32)
    end
    isempty(env) && reject("free de Bruijn index")
    tick!(e)
    v = evalspine(e,id,env,sub)
    scopeput!(table(e,Val(:agrees)),key,h,UInt64(word(env)) << 32 | word(v))
    v
end
# Whether two environments hold the same values in the slots named by `mask`.
function agree(e::ExportEnv,a::Env,b::Env,mask::UInt64)::Bool
    envs = e.store.envs
    while mask != 0 && a != b
        (isempty(a) || isempty(b)) && return false
        ra,rb = (@inbounds envs[ordinal(a)]),(@inbounds envs[ordinal(b)])
        isodd(mask) && ra.head != rb.head && return false
        a,b,mask = ra.tail,rb.tail,mask >> 1
    end
    true
end
function evalnode(e::ExportEnv,id::Int32,n::Node,env::Env,sub::Int32)::Value
    tick!(e)
    n.tag == App && return evalspine(e,id,env,sub)
    n.tag == Lam && return evalbinder(e,id,n,env,sub,false)
    n.tag == Pi && return evalbinder(e,id,n,env,sub,true)
    n.tag == Proj && return mkproj(e,n.a,n.b,@evaluate(e,n.c,env,sub))
    if n.tag == LetTerm
        value = readszero(@inbounds e.nodes[n.c]) ? @evaluate(e,n.b,env,sub) : UNUSED
        return @evaluate(e,n.c,pushenv(e,env,value),sub)
    end
    n.tag == Annot && return @evaluate(e,n.a,env,sub)
    evalleaf(e,n,sub)
end
# Constants, sorts and literals; kept out of line with their allocations.
@noinline function evalleaf(e::ExportEnv,n::Node,sub::Int32)::Value
    n.tag == ConstTerm && return mkconst(e,n.a,instantiate(e,n.b,sub))
    n.tag == SortTerm && return mksort(e,instantiatelevel(e,n.a,sub))
    n.tag == NatLit && return mknat(e,natliteral(e,n.a))
    n.tag == StrLit && return mkstring(e,n.a)
    decline("evaluation of $(n.tag)")
end
function natliteral(e::ExportEnv,i::Int32)::Union{UInt64,BigInt}
    known = get(e.numbers,i,nothing)
    isnothing(known) || return known
    str = e.literals[i]
    !isempty(str) && all(c->'0' <= c <= '9',str) || reject("invalid natural literal")
    small = ncodeunits(str) <= 20 ? tryparse(UInt64,str) : nothing
    e.numbers[i] = isnothing(small) ? parse(BigInt,str) : small
end
# Evaluate the arguments outermost first, each into its source position.
@noinline function evalspine(e::ExportEnv,id::Int32,env::Env,sub::Int32)::Value
    base = e.stack.top
    n = @inbounds e.nodes[id]
    len = shortspinelength(n)
    k = len < SPINE_LIMIT ? Int(len) : longspinelength(e,n)
    reserve!(e,Val(:stack),k)
    e.stack.top = base+k
    for i in k:-1:1
        x = iszero(n.c) ? @evaluate(e,n.b,env,sub) : envget(e,env,n.c-Int32(1))
        @inbounds e.stack.items[base+i] = x
        id = n.a
        n = @inbounds e.nodes[id]
    end
    result = n.tag == ConstTerm ? extendspine(e,evalconsthead(e,id,n,sub),nothing,nothing,base+1,base+k) :
        apply(e,@evaluate(e,id,env,sub,n),ONSTACK,base+1,base+k)
    truncate!(e.stack,base)
    result
end
@noinline function longspinelength(e::ExportEnv,n::Node)::Int
    k = 0
    while n.tag == App
        k += 1
        n = @inbounds e.nodes[n.a]
    end
    k
end
# Closures that agree on every slot they read are one value: after trimming,
# the binder is memoized under the trimmed environment as well.
function evalbinder(e::ExportEnv,id::Int32,n::Node,env::Env,sub::Int32,pi::Bool)::Value
    inner = trim(e,env,id)
    (inner == env || isempty(inner)) && return closure(e,n,inner,sub,pi)
    key = EnvKey(id,sub,inner)
    h = keyhash(key)
    known = getvalue(e,Val(:evals),key,h)
    isnone(known) || return known
    putvalue!(e,Val(:evals),key,h,closure(e,n,inner,sub,pi))
end
function closure(e::ExportEnv,n::Node,env::Env,sub::Int32,pi::Bool)::Value
    dom = pi ? @evaluate(e,n.a,env,sub) : delayed(e,n.a,env,sub)
    mkbinder(e,pi,false,n.b,dom,env,sub)
end
function delayed(e::ExportEnv,id::Int32,env::Env,sub::Int32)::Value
    n = @inbounds e.nodes[id]
    n.tag in (SortTerm,ConstTerm,Bound) && return @evaluate(e,id,env,sub)
    newvalue!(e,Rec(KDELAYED,isopen(e,env),id,0,ordinal(env),sub))
end
function forcedelayed(e::ExportEnv,v::Value)::Value
    result = getcore(e,v)
    isnone(result) || return result
    r = rec(e,v)
    setcore!(e,v,@evaluate(e,r.a,Env(r.c),r.d))
end

# Instantiate a closure with an argument.
function enter(e::ExportEnv,b::Value,arg::Value)::Value
    r = rec(e,b)
    n = @inbounds e.nodes[r.a]
    parent = Env(r.c)
    !r.typed && n.tag == Bound && return instbound(e,n.a,parent,arg)
    env = isclosed(n) ? EMPTY : pushenv(e,parent,readszero(n) ? arg : UNUSED)
    r.typed ? infer(e,r.a,env,r.d,false) : @evaluate(e,r.a,env,r.d,n)
end
@inline instbound(e::ExportEnv,i::Int32,env::Env,arg::Value)::Value =
    iszero(i) ? arg : envget(e,env,i-Int32(1))
@noinline function instfirst(e::ExportEnv,p::Value,arg::Value)::Value
    r = rec(e,p)
    r.typed && return enter(e,p,arg)
    n = @inbounds e.nodes[r.a]
    if !readszero(n)
        v = isclosed(n) ? @evaluate(e,r.a,EMPTY,r.d) : enter(e,p,UNUSED)
        return setcore!(e,p,v)
    end
    setcore!(e,p,UNUSED)
    @instdependent(e,p,arg)
end
@noinline function newinst(e::ExportEnv,p::Value,arg::Value,key::UInt64)::Value
    v = enter(e,p,arg)
    known,slot = pairlookup(e.tables.insts,key)
    if iszero(known)
        pairinsert!(e.tables.insts,key,slot,word(v) % UInt32) && growtable!(e,Val(:insts))
    end
    v
end

# Arguments are read in place, at positions `lo:hi` of the evaluation stack
# or of the store's argument pool. Both only grow while a caller reads them,
# and growth copies the slots in use, so positions survive nested evaluation.
const ONSTACK = false
const INPOOL = true
@inline argsource(e::ExportEnv,pool::Bool)::Memory{Value} = pool ? e.store.args : e.stack.items
@inline argsource(e::ExportEnv,::Nothing)::Memory{Value} = e.stack.items
@inline argat(e::ExportEnv,pool::Bool,j::Int)::Value = @inbounds argsource(e,pool)[j]

function apply(e::ExportEnv,f::Value,pool::Bool,lo::Int,hi::Int)::Value
    i = lo
    while i <= hi
        r = rec(e,f)
        if r.kind == KBINDER && !r.pi
            f,i = betarun(e,f,r,pool,i,hi)
        elseif r.kind in (KAPP,KCONST,KVAR,KPROJ)
            return extendspine(e,f,r,pool,i,hi)
        else
            reject("application of a non-function")
        end
    end
    f
end
# Apply `f` to the arguments of the spine `v`.
function applyspine(e::ExportEnv,f::Value,v::Value)::Value
    r = rec(e,v)
    apply(e,f,INPOOL,Int(r.b)+1,Int(r.b)+Int(r.c))
end
# Apply `f` to values held elsewhere, pushing them onto the stack first.
function applyvalues(e::ExportEnv,f::Value,xs)::Value
    base = e.stack.top
    for x in xs
        pushstack!(e,Val(:stack),x::Value)
    end
    result = apply(e,f,ONSTACK,base+1,e.stack.top)
    truncate!(e.stack,base)
    result
end
apply(e::ExportEnv,f::Value,args::Union{Tuple,AbstractVector{Value}}) = applyvalues(e,f,args)
applyval(e::ExportEnv,f::Value,x::Value) = applyvalues(e,f,(x,))
# Bind nested lambdas at once and evaluate only the innermost body.
@noinline function betarun(e::ExportEnv,f::Value,r::Rec,pool::Bool,i::Int,hi::Int)
    r.typed && return enter(e,f,argat(e,pool,i)),i+1
    body = r.a
    env = Env(r.c)
    while true
        n = @inbounds e.nodes[body]
        n.tag == Bound && return instbound(e,n.a,env,argat(e,pool,i)),i+1
        if isclosed(n)
            env = EMPTY
        else
            arg = readszero(n) ? argat(e,pool,i) : UNUSED
            env = pushenv(e,env,arg)
        end
        i += 1
        (i <= hi && n.tag == Lam) || return @evaluate(e,body,env,r.d,n),i
        body = n.b
    end
end

# Hash consecutive 32-bit argument handles. The word and doubleword CRC
# operations compose identically, including when a prefix ends on an odd slot.
@static if Sys.ARCH === :aarch64
    @inline crcarg(h::UInt32,x::UInt32)::UInt32 =
        ccall("llvm.aarch64.crc32cw",llvmcall,UInt32,(UInt32,UInt32),h,x)
    @inline function spinehash(h::UInt32,src::Memory{Value},i::Int,hi::Int)::UInt32
        while i < hi
            pair = word(@inbounds src[i]) | (word(@inbounds src[i+1]) << 32)
            h = crcstep(h,pair)
            i += 2
        end
        i == hi ? crcarg(h,word(@inbounds src[i]) % UInt32) : h
    end
else
    @inline function spinehash(h::UInt32,src::Memory{Value},i::Int,hi::Int)::UInt32
        for j in i:hi
            h = crcstep(h,word(@inbounds src[j]))
        end
        h
    end
end

# A constant syntax head is closed, unprefixed, and receives stack arguments.
@inline spineprefix(f::Value,::Nothing) = (f,Int32(0),0,ordinal(f) % UInt32)
@inline function spineprefix(f::Value,r::Rec)
    r.kind == KAPP && return (Value(r.a),r.b,Int(r.c),r.d % UInt32)
    f,Int32(0),0,ordinal(f) % UInt32
end
# Extend a neutral value by the arguments at `i:hi`, interning the spine.
function extendspine(e::ExportEnv,f::Value,r::Union{Nothing,Rec},pool::Union{Nothing,Bool},i::Int,hi::Int)::Value
    head,offset,k,seed = spineprefix(f,r)
    src = argsource(e,pool)
    h = spinehash(seed,src,i,hi)
    slots = e.tables.spines.slots
    mask = length(slots)-1
    slot = (h & mask) % Int+1
    while true
        s = @inbounds slots[slot]
        iszero(s) && break
        if s % UInt32 == h
            v = Value(s >> 32)
            samespine(e,v,head,offset,k,src,i,hi) && return v
        end
        slot = (slot & mask)+1
    end
    newspine!(e,slot,h,head,r,k,pool,i,hi)
end
# Compare the candidate's head and the two contiguous argument ranges.
@inline function samespine(e::ExportEnv,v::Value,head::Value,base::Int32,k::Int,
    src::Memory{Value},i::Int,hi::Int)::Bool
    r = rec(e,v)
    r.a == ordinal(head) && r.c == k+hi-i+1 || return false
    args = e.store.args
    for j in 1:k
        @inbounds args[r.b+j] == args[base+j] || return false
    end
    for j in i:hi
        @inbounds args[r.b+k+j-i+1] == src[j] || return false
    end
    true
end
@noinline function newspine!(e::ExportEnv,slot::Int,h::UInt32,head::Value,r::Union{Nothing,Rec},k::Int,
    pool::Union{Nothing,Bool},i::Int,hi::Int)::Value
    k = isnothing(r) ? 0 : k
    n = k+hi-i+1
    base = pushargs!(e,n)
    args,src = e.store.args,argsource(e,pool)
    open = false
    if !isnothing(r)
        k != 0 && copyto!(args,base+1,args,r.b+1,k)
        open = r.open
    end
    for j in i:hi
        x = @inbounds src[j]
        @inbounds args[base+k+j-i+1] = x
        open |= isopen(e,x)
    end
    v = newvalue!(e,Rec(KAPP,open,ordinal(head),base,n,h % Int32))
    addspine!(e,slot,h,v)
end
function addspine!(e::ExportEnv,slot::Int,key::UInt32,v::Value)::Value
    t = e.tables.spines
    @inbounds t.slots[slot] = (word(v) << 32) | UInt64(key)
    t.count += 1
    2t.count > length(t.slots) && growspines!(e)
    v
end
@noinline function growspines!(e::ExportEnv)
    t = e.tables.spines
    old = t.slots
    t.slots = fill!(Memory{UInt64}(undef,2length(old)),0)
    mask = length(t.slots)-1
    for s in old
        iszero(s) && continue
        i = ((s % UInt32) & mask) % Int+1
        while !iszero(@inbounds t.slots[i])
            i = (i & mask)+1
        end
        @inbounds t.slots[i] = s
    end
end
