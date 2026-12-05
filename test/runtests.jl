using Test, Lean

const K = Lean
const HEADER = """{"meta":{"format":{"version":"3.1.0"}}}"""

include("ndjson_fixtures.jl")
include("api.jl")

function verdict(text)
    try
        K.check(IOBuffer(text))
        0
    catch err
        err isa K.Verdict || rethrow()
        err.code
    end
end

@testset "dependent identity" begin
    records = [
        HEADER,
        """{"in":1,"str":{"pre":0,"str":"id"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"bvar":0,"ie":1}""",
        """{"bvar":1,"ie":2}""",
        """{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":3}""",
        """{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":4}""",
        """{"ie":5,"lam":{"binderInfo":"default","body":1,"name":0,"type":1}}""",
        """{"ie":6,"lam":{"binderInfo":"default","body":5,"name":0,"type":0}}""",
        """{"def":{"name":1,"levelParams":[],"type":4,"value":6,"safety":"safe","all":[1]}}""",
    ]
    valid = join(records,"\n")
    @test verdict(valid) == 0
    @test verdict(replace(valid,"\"value\":6"=>"\"value\":5")) == 1
    @test verdict(replace(valid,"\"body\":1,\"name\":0"=>"\"body\":2,\"name\":0")) == 1
    @test verdict(replace(valid,"\"body\":5"=>"\"body\":30")) == 1
    @test verdict(replace(valid,":"=>" : ")) == 0
    @test verdict(replace(valid,"3.1.0"=>"4.0.0")) == 2
end

@testset "block boundary inside UTF-8" begin
    row = "a"^(2^20-1) * "αz"
    got = String[]
    K.eachrecord(s->push!(got,s),IOBuffer(row * "\nb"))
    @test got == [row,"b"]
    mktemp() do _,io
        write(io,"header\n",row,"\nb")
        seekstart(io)
        readline(io)
        records = AbstractString[]
        K.eachrecord(s->push!(records,s),io)
        @test records == [row,"b"]
    end
end

@testset "compact application records in input blocks" begin
    prefix = """{"ie":0,"sort":0}""" * "\n"
    row = """{"app":{"arg":0,"fn":0},"ie":1}"""
    function readrows(rows)
        K.readexport((args...) -> nothing,IOBuffer(HEADER * "\n" * rows))
    end
    crossesblock = " "^(2^20-ncodeunits(prefix)-8) * prefix * row * "\n"
    for rows in (prefix * row * "\n",prefix * row,prefix * row * "\r\n",crossesblock)
        @test readrows(rows).nodes[2] === K.Node(K.App,1,1)
    end
    @test verdict(HEADER * "\n" * prefix * row * "junk\n") == 1
    sparse = """{"ie":12000000,"sort":0}"""
    wide = """{"app":{"arg":12000000,"fn":12000000},"ie":123456789}"""
    @test readrows(sparse * "\n" * wide * "\n").nodes[2] === K.Node(K.App,1,1)
    for (decimal,value) in (("12345678",12345678),("987654321",987654321),
                            ("2147483646",2147483646),("2147483647",-1),
                            ("1234567:",1234567),("012345678",-1))
        cursor = K.Cursor(decimal * ",",1)
        @test K.compactindex!(cursor) == value
    end
end

@testset "universes" begin
    u = K.Universes()
    a = K.universe!(u,K.LParam,2)
    b = K.universe!(u,K.LParam,3)
    level(t,x,y=0) = K.universe!(u,t,x,y)
    @test K.ueq(u,level(K.LIMax,a,a),a)
    @test K.ueq(u,level(K.LIMax,a,level(K.LSucc,b)),
                  level(K.LMax,level(K.LSucc,b),a))
    @test !K.ueq(u,level(K.LIMax,a,b),level(K.LMax,a,b))
    for base in (K.ZERO,a,level(K.LMax,a,b),level(K.LIMax,a,b))
        succ = level(K.LSucc,base)
        count = length(u.nodes)
        @test level(K.LSucc,base) == succ
        @test length(u.nodes) == count
        @test u.hasparams[succ] == u.hasparams[base]
    end
end

@testset "arithmetic fingerprints include dependencies" begin
    function signature(dependency)
        records = [
            HEADER,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"in":2,"str":{"pre":0,"str":"B"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"sort":1}""",
            """{"axiom":{"name":1,"type":$dependency,"levelParams":[],"isUnsafe":false}}""",
            """{"ie":2,"const":{"name":1,"us":[]}}""",
            """{"axiom":{"name":2,"type":2,"levelParams":[],"isUnsafe":false}}""",
        ]
        result = String[]
        K.readexport(IOBuffer(join(records,"\n"))) do e,kind,d
            K.checkdecl!(e,kind,d)
            ids = K.groupnames(e,kind,d)
            hash = K.fingerprint(e,kind,d,ids)
            e.fingerprints[only(ids)] = hash
            push!(result,hash)
        end
        last(result)
    end
    @test signature(0) != signature(1)
end

@testset "sparse export IDs" begin
    records = [
        HEADER,
        """{"in":9,"str":{"pre":0,"str":"P"}}""",
        """{"il":8,"succ":0}""",
        """{"il":1,"succ":8}""",
        """{"ie":300000000,"sort":1}""",
        """{"axiom":{"name":9,"type":300000000,"levelParams":[],"isUnsafe":false}}""",
    ]
    text = join(records,"\n")
    @test verdict(text) == 0
    @test verdict(replace(text,"\"type\":300000000"=>"\"type\":2")) == 1
    @test verdict(replace(text,"\"il\":1"=>"\"il\":8")) == 1
end

@testset "shared declaration type with different universe parameters" begin
    rows = [HEADER]
    for (i,label) in enumerate(("u","A","B"))
        push!(rows,fixturejson((;var"in"=i,str=(;pre=0,str=label))))
    end
    push!(rows,fixturejson((;il=1,param=1)),fixturejson((;ie=0,sort=1)))
    ax(name,params) = fixturejson((;axiom=(;name,type=0,levelParams=params,isUnsafe=false)))
    push!(rows,ax(2,[1]))
    @test verdict(join([rows;ax(3,[1])],"\n")) == 0
    @test verdict(join([rows;ax(3,Int[])],"\n")) == 1
end

@testset "proof irrelevance for function-valued fields" begin
    # P : Prop, F : (P → P) → Prop, h : ∀ f, F f
    # theorem t (f g : P → P) : F g := h f
    records = Any[]
    for (i,label) in enumerate(["P","F","h","t"])
        push!(records,(;var"in"=i,str=(;pre=0,str=label)))
    end
    add(x) = push!(records,x)
    c(i,n) = add((;ie=i,var"const"=(;name=n,us=Int[])))
    bind(i,tag,dom,body) = add(Dict("ie"=>i,tag=>(;binderInfo="default",name=0,type=dom,body)))
    ax(n,t) = add((;axiom=(;name=n,type=t,levelParams=Int[],isUnsafe=false)))
    add((;il=1,succ=0))
    add((;ie=0,sort=0))
    add((;ie=1,sort=1))
    ax(1,0)
    c(2,1)
    bind(3,"forallE",2,2)
    bind(4,"forallE",3,0)
    ax(2,4)
    c(5,2)
    add((;ie=6,bvar=0))
    add((;ie=7,bvar=1))
    add((;ie=8,app=(;fn=5,arg=6)))
    bind(9,"forallE",3,8)
    ax(3,9)
    c(10,3)
    add((;ie=11,app=(;fn=10,arg=7)))
    bind(12,"forallE",3,9)
    bind(13,"lam",3,11)
    bind(14,"lam",3,13)
    add((;thm=(;name=4,type=12,value=14,levelParams=Int[],all=[4])))
    exporttext() = join([HEADER;fixturejson.(records)],"\n")
    @test verdict(exporttext()) == 0
    records[8] = (;axiom=(;name=1,type=1,levelParams=Int[],isUnsafe=false))
    @test verdict(exporttext()) == 1
end

@testset "deep closed natural-number evaluation" begin
    e = K.ExportEnv()
    e.fuel = 100_000
    add = Int32(5)
    e.native[add] = :add
    head = K.VConst(add,Int32[])
    one = K.VNat(BigInt(1))
    value = one
    for _ in 1:2048
        value = K.VApp(K.VApp(head,value),one)
        @assert K.closedarg(e,value,16)
    end
    result = K.whnf(e,value)
    @test result isa K.VNat && result.value == 2049
end

@testset "deep lambda body obligations" begin
    # f : (P → P) → P. Use the outermost bound variable below 4096 lambdas.
    function nested(bad)
        n = 4096
        rows = Any[]
        for (i,label) in enumerate(("P","f","example"))
            push!(rows,(;var"in"=i,str=(;pre=0,str=label)))
        end
        binder(dom,body) = (;binderInfo="default",name=0,type=dom,body)
        ax(name,type) = (;axiom=(;name,type,levelParams=Int[],isUnsafe=false))
        push!(rows,(;ie=0,sort=0),ax(1,0),(;ie=1,var"const"=(;name=1,us=Int[])),
              (;ie=2,forallE=binder(1,1)),(;ie=3,forallE=binder(2,1)),ax(2,3),
              (;ie=4,var"const"=(;name=2,us=Int[])),(;ie=5,bvar=n-1))
        body = bad ? 0 : 5
        for i in 1:n
            lam = 4+2i
            push!(rows,(;ie=lam,lam=binder(1,body)),(;ie=lam+1,app=(;fn=4,arg=lam)))
            body = lam+1
        end
        push!(rows,(;thm=(;name=3,type=1,value=body,levelParams=Int[],all=[3])))
        join([HEADER;fixturejson.(rows)],"\n")
    end
    @test verdict(nested(false)) == 0
    @test verdict(nested(true)) == 1
end

@testset "deep application checks its innermost argument" begin
    # P : Prop, f : P → P, h : P. Build f (f (... h)) with 8000 nodes.
    function chain(leaf)
        rows = String[HEADER]
        for (i,s) in enumerate(("P","f","h","result"))
            push!(rows, fixturejson((;var"in"=i,str=(;pre=0,str=s))))
        end
        add(row) = push!(rows,fixturejson(row))
        axiom(name,type) = add((;axiom=(;name,type,levelParams=Int[],isUnsafe=false)))
        constant(ie,name) = add((;ie,var"const"=(;name,us=Int[])))
        add((;ie=0,sort=0))
        axiom(1,0)
        constant(1,1)
        add((;ie=2,forallE=(;binderInfo="default",name=0,type=1,body=1)))
        axiom(2,2)
        constant(3,2)
        axiom(3,1)
        constant(4,3)
        arg = leaf
        for ie in 5:8004
            add((;ie,app=(;fn=3,arg)))
            arg = ie
        end
        add((;thm=(;name=4,type=1,value=arg,levelParams=Int[],all=[4])))
        join(rows,"\n")
    end
    @test verdict(chain(4)) == 0
    @test verdict(chain(1)) == 1
end

@testset "application arity overflow" begin
    h = K.VSort(K.ZERO)
    full = K.VApp(h,h,h,nothing,typemax(Int32),false)
    err = try
        K.VApp(full,h)
        nothing
    catch ex
        ex
    end
    @test err isa K.Verdict && err.code == 2
end

@testset "forwarded matcher fields and trailing arguments" begin
    e = K.ExportEnv()
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    sort = node(K.Node(K.SortTerm,K.ZERO))
    bound(i) = node(K.Node(K.Bound,i))
    lam(b) = node(K.Node(K.Lam,sort,b))
    app(f,x) = node(K.Node(K.App,f,x))
    matcher,ctor,wrapper = Int32(2),Int32(3),Int32(4)
    head = node(K.Node(K.ConstTerm,matcher,1))
    # The verified inner matcher passes two fields after a constructor parameter.
    direct = K.CaseAnalysis(2,1,Dict(ctor=>K.CaseBranch(2,1,2)))
    e.declarations[matcher] = K.Declaration(Int32[],sort,0,0,nothing,direct)
    # λ major f extra => matcher major (λ a b => f b a extra) extra
    branch = app(app(app(bound(3),bound(0)),bound(1)),bound(2))
    wrapped(minor) = lam(lam(lam(app(app(app(head,bound(2)),lam(lam(minor))),bound(0)))))
    body = wrapped(branch)
    plan = K.casesbody(e,body)
    @test plan isa K.CaseAnalysis
    e.declarations[wrapper] = K.Declaration(Int32[],sort,body,0,nothing,plan)
    ty = K.VSort(K.ZERO)
    f,x,a,b,param = (K.VVar(i,ty) for i in 1:5)
    major = foldl(K.VApp,(param,a,b);init=K.VConst(ctor,Int32[]))
    call = foldl(K.VApp,(major,f,x);init=K.VConst(wrapper,Int32[]))
    h,args = K.spine(K.casevalue(e,call,plan))
    @test h === f
    @test args == [b,a,x,x]
    # Open subexpressions in the branch see both constructor fields.
    body = wrapped(app(bound(3),app(bound(1),bound(0))))
    plan = K.casesbody(e,body)
    e.declarations[wrapper] = K.Declaration(Int32[],sort,body,0,nothing,plan)
    e.betas = e.fuel = 1000
    h,args = K.spine(K.casevalue(e,call,plan))
    @test h === f && length(args) == 2 && args[2] === x
    inner,fields = K.spine(args[1])
    @test inner === a && fields == [b]

    # The wrapper branches on a projected field of its argument.
    box,mkbox,unbox = Int32(5),Int32(6),Int32(7)
    e.structures[box] = K.StructInfo(mkbox,0,1,false,false)
    e.declarations[unbox] = K.Declaration(Int32[],sort,0,0,K.FieldProjection(1,1,box,0),nothing)
    projected = app(node(K.Node(K.ConstTerm,unbox,1)),bound(1))
    body = lam(lam(app(app(head,projected),bound(0))))
    plan = K.casesbody(e,body)
    e.declarations[wrapper] = K.Declaration(Int32[],sort,body,0,nothing,plan)
    wrap(v) = K.VApp(K.VApp(K.VConst(wrapper,Int32[]),v),f)
    boxed = K.VApp(K.VConst(mkbox,Int32[]),major)
    @test K.spine(K.casevalue(e,wrap(boxed),plan)) == (f,[a,b])
    @test isnothing(K.casevalue(e,wrap(x),plan))
end

@testset "universe substitution in a nested matcher branch" begin
    e = K.ExportEnv()
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    u,v,p,q = Int32[11,12,13,14]
    param(n) = K.universe!(e.universes,K.LParam,n)
    branch = node(K.Node(K.SortTerm,param(u)))
    matcher,ctor,wrapper = Int32[2,3,4]
    inner = K.CaseAnalysis(1,1,Dict(ctor=>K.CaseBranch(0,0,0,Int32[-branch])))
    e.declarations[matcher] = K.Declaration([u,v],branch,0,0,nothing,inner)

    # The inner branch returns Sort u. The wrapper passes q for u.
    push!(e.arguments,[param(q),param(p)])
    head = node(K.Node(K.ConstTerm,matcher,length(e.arguments)))
    arg = node(K.Node(K.Bound,0))
    call = node(K.Node(K.App,head,arg))
    domain = node(K.Node(K.SortTerm,K.ZERO))
    body = node(K.Node(K.Lam,domain,call))
    plan = K.casesbody(e,body)
    e.declarations[wrapper] = K.Declaration([p,q],domain,body,0,nothing,plan)
    one = K.universe!(e.universes,K.LSucc,K.ZERO)
    for levels in ([K.ZERO,one],[one,K.ZERO])
        x = K.VApp(K.VConst(wrapper,levels),K.VConst(ctor,K.NOLEVELS))
        @test K.casevalue(e,x,plan) == K.VSort(levels[2])
    end
end

@testset "evaluation under different binders" begin
    e = K.ExportEnv()
    # λ z : Prop, #2 reads only the second enclosing variable.
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,1,K.Node(K.Bound,2))
    K.addnode!(e,2,K.Node(K.Lam,1,2))
    K.use!(e,3)
    K.use!(e,3)
    ty = K.VSort(K.ZERO)
    x,y = K.VVar(0,ty),K.VVar(0,ty)
    parent = K.freshbinding(e,nothing,ty)
    nested = K.freshbinding(e,parent,ty)
    @test nested.val !== parent.val
    @test K.freshbinding(e,nothing,K.VSort(2)).val !== parent.val
    @test K.freshbinding(e,K.bind(nothing,x,ty),ty).val !== nested.val
    function under(outer,inner)
        ctx = K.bind(K.bind(nothing,outer,ty),inner,ty)
        K.evaluate(e,Int32(3),K.Scope(ctx,Int32[],Int32[]))
    end
    f = under(x,x)
    @test under(x,y) === f
    @test K.enter(e,f,y) === x
    @test K.enter(e,under(y,x),x) === y

    # λ z : Prop, #1 #3 depends on the nearest and third-nearest locals.
    K.addnode!(e,3,K.Node(K.Bound,1))
    K.addnode!(e,4,K.Node(K.Bound,3))
    K.addnode!(e,5,K.Node(K.App,4,5))
    K.addnode!(e,6,K.Node(K.Lam,1,6))
    K.use!(e,7)
    K.use!(e,7)
    function applied(outer,middle,inner)
        ctx = K.bind(K.bind(K.bind(nothing,outer,ty),middle,ty),inner,ty)
        f = K.evaluate(e,Int32(7),K.Scope(ctx,Int32[],Int32[]))
        K.enter(e,f,x)
    end
    @test applied(x,y,y).arg === x
    @test applied(y,y,y).arg === y
    @test applied(y,x,x).fn === x
end

@testset "exact arithmetic at the machine-word boundary" begin
    e = K.ExportEnv()
    w = typemax(UInt64)
    value(op,x,y) = K.computeop(e,op,x,y).value
    @test value(:add,w,UInt64(1)) == big(2)^64
    @test value(:mul,w,w) == BigInt(w)^2
    @test value(:sub,UInt64(0),w) == 0
    @test value(:shiftLeft,UInt64(1),UInt64(64)) == big(2)^64
    @test value(:shiftRight,big(2)^64,UInt64(1)) == big(2)^63
    @test value(:pow,UInt64(2),UInt64(128)) == big(2)^128
    @test value(:div,w,UInt64(0)) == 0
    @test value(:mod,w,UInt64(0)) == w
    @test_throws K.Verdict value(:pow,w,w)
end

@testset "signed constructor arithmetic" begin
    e = K.ExportEnv()
    e.fuel = 1000
    e.intctors = (Int32(4),Int32(5))
    function integer(x)
        negative = x < 0
        ctor = K.VConst(e.intctors[negative ? 2 : 1],Int32[])
        K.VApp(ctor,K.VNat(negative ? -(x+1) : x))
    end
    function result(op,xs...)
        v = K.VConst(Int32(6),Int32[])
        for x in xs
            v = K.VApp(v,integer(x))
        end
        K.signednumber(e,K.signedop(e,v,op))
    end
    w = big(2)^64
    @test result(:add,-7,7) == 0
    @test result(:sub,1,w) == 1-w
    @test result(:neg,-w) == w
    @test result(:mul,-w,-w) == w^2
    @test result(:mul,-w,w÷2) == typemin(Int128)
end

@testset "list equations depend on the checked body" begin
    fixture = read(joinpath(@__DIR__,"fixtures","list-rules.ndjson"),String)
    function checklists(mapname,foldname)
        input = replace(fixture,mapname=>"map",foldname=>"foldr","kernelTestZipShortest"=>"zipWithAll")
        K.readexport(K.checkgroup!,IOBuffer(input))
    end
    listname(e,n) = e.parts[(e.parts[(Int32(1),"List")],n)]
    e = checklists("kernelTestMap","kernelTestFoldr")
    @test e.listrules[listname(e,"map")].op === :map
    @test e.listrules[listname(e,"foldr")].op === :foldr
    bad = checklists("kernelTestEmpty","kernelTestInit")
    @test !haskey(bad.listrules,listname(bad,"map"))
    @test !haskey(bad.listrules,listname(bad,"foldr"))

    # This zip truncates at the shorter list. The mixed cases must fall
    # back to its checked body even though both same-shape equations hold.
    id = listname(e,"zipWithAll")
    rule = e.listrules[id]
    @test rule.cases == (K.casebit(false,false) | K.casebit(true,true))
    levels = fill(K.ZERO,3)
    h = K.VConst(id,levels)
    a = K.VSort(K.ZERO)
    ty = K.decltype(e,id,levels)
    for _ in 1:3
        ty = K.enter(e,ty,a)
    end
    f = K.VVar(0,ty.dom)
    prefix = K.applied(e,h,(a,a,a,f))
    nil = K.VApp(K.VConst(rule.nil,[K.ZERO]),a)
    cons = K.applied(e,K.VConst(rule.cons,[K.ZERO]),(a,K.VVar(1,a),nil))
    run(x,y) = K.zipstep(e,rule,K.applied(e,prefix,(x,y)),h)
    @test run(nil,nil).head.name == rule.nil
    @test run(cons,cons).head.name == rule.cons
    @test isnothing(run(nil,cons))
    @test isnothing(run(cons,nil))
end

@testset "conversion of iterated neutral functions" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 100_000
    # A : Type, f g : A → A, x y : A
    A = K.VVar(0,K.VSort(K.universe!(e.universes,K.LSucc,K.ZERO)))
    K.addnode!(e,0,K.Node(K.Bound,1))
    scope = K.Scope(K.bind(nothing,A,A.ty),Int32[],Int32[])
    arrow = K.VBinder(true,A,K.Closure(1,scope,false))
    f,g = K.VVar(1,arrow),K.VVar(2,arrow)
    x,y = K.VVar(3,A),K.VVar(4,A)
    function iter(n,fn,arg)
        for _ in 1:n
            arg = K.VApp(fn,arg)
        end
        arg
    end
    @test K.compareval(e,iter(4096,f,x),iter(4096,f,x),5)
    @test !K.compareval(e,iter(4,f,x),iter(4,f,y),5)
    @test !K.compareval(e,iter(4,f,x),iter(3,f,x),5)
    @test !K.compareval(e,iter(4,f,x),iter(4,g,x),5)
end

@testset "natural offsets over a shared base" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 1000
    e.nat = (Int32(2),Int32(3),Int32(4))
    add = K.VConst(Int32(5),K.NOLEVELS)
    e.native[add.name] = :add
    x,y = (K.VVar(i,K.VConst(e.nat[1],K.NOLEVELS)) for i in 1:2)
    plus(v,n) = K.VApp(K.VApp(add,v),K.VNat(n))
    @test K.compareval(e,plus(plus(x,1),2),plus(x,3),2)
    @test !K.compareval(e,plus(plus(x,1),2),plus(x,4),2)
    @test isnothing(K.sameoffset(e,plus(x,1),plus(y,1)))
    @test isnothing(K.sameoffset(e,plus(x,4097),plus(x,4097)))
    @test K.speculate(e) do env
        K.computeop(env,:pow,UInt64(2),UInt64(8_000_001))
    end === false
end

@testset "compact names and primitive lookup" begin
    env = K.ExportEnv()
    rows = ["""{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":1,"str":"div"}}""",
            """{"in":3,"str":{"pre":0,"str":"α"}}""",
            """{"in":4,"str":{"pre":3,"str":"div"}}""",
            """{"in":5,"num":{"i":12,"pre":0}}""",
            """{"in":6,"str":{"pre":0,"str":""}}"""]
    for row in rows
        @test K.fastrecord!(env,row)
    end
    @test K.primitivepath(env,K.name(env,2)) == K.qualified(env,K.name(env,2))
    @test isnothing(K.primitivepath(env,K.name(env,4)))
    @test K.qualified(env,K.name(env,6)) == ("",)
    for (i,part) in enumerate(("a\"b",Int64(3000000000)))
        row = part isa String ? """{"in":7,"str":{"pre":0,"str":$(fixturejson(part))}}""" :
                                """{"in":8,"num":{"i":$part,"pre":0}}"""
        @test !K.fastrecord!(env,row)
        K.record!(nothing,env,K.readjson(row))
        @test K.qualified(env,K.name(env,6+i)) == (part,)
    end
end

@testset "compact universe argument arrays" begin
    env = K.ExportEnv()
    row(i,us) = """{"const":{"name":0,"us":$us},"ie":$i}"""
    for (i,us) in enumerate(("[0,0]", "[0]", "[0,0]", "[]"))
        @test K.fastrecord!(env,row(i-1,us))
    end
    @test env.nodes[1].b == env.nodes[3].b
    @test env.arguments[env.nodes[1].b] == [K.ZERO,K.ZERO]
    @test env.arguments[env.nodes[2].b] == [K.ZERO]
    @test env.nodes[4].b == 1
    for (id,us) in ((4,"[ ]"),(5,"[0, 0]"))
        text = row(id,us)
        @test !K.fastrecord!(env,text)
        K.record!(nothing,env,K.readjson(text))
    end
    @test env.nodes[5].b == 1
    @test env.nodes[6].b == env.nodes[1].b
end

@testset "closed cache collisions preserve the complete key" begin
    @test_throws ArgumentError K.ClosedValues(0)
    cache = K.ClosedValues(1)
    first = (Int32(5),Int32(1))
    otherexpr = (Int32(9),Int32(1))
    othersub = (Int32(9),Int32(2))
    a,b,c = (K.VVar(i,K.VSort(K.ZERO)) for i in 1:3)

    cache[first] = a
    @test get(cache,first,nothing) === a
    cache[otherexpr] = b
    @test isnothing(get(cache,first,nothing))
    @test get(cache,otherexpr,nothing) === b
    cache[othersub] = c
    @test isnothing(get(cache,otherexpr,nothing))
    @test get(cache,othersub,nothing) === c
    @test length(cache) == 1

    empty!(cache)
    @test isempty(cache)
    @test isnothing(get(cache,othersub,nothing))
end

@testset "closed Pi under two universe substitutions" begin
    e = K.ExportEnv(evaluations=K.ClosedValues(1),checkedtypes=K.ClosedValues(1))
    parameter = Int32(2)
    u = K.universe!(e.universes,K.LParam,parameter)
    one = K.universe!(e.universes,K.LSucc,K.ZERO)
    K.addnode!(e,0,K.Node(K.SortTerm,u))
    K.addnode!(e,1,K.Node(K.Pi,1,1))
    for level in (K.ZERO,one,K.ZERO,one)
        scope = K.Scope(nothing,[parameter],[level])
        @test K.evaluate(e,Int32(2),scope).dom.level == level
        inferred = K.infer(e,Int32(2),scope)
        @test K.ueq(e.universes,inferred.level,K.universe!(e.universes,K.LSucc,level))
    end
end

@testset "open-term cache collisions during evaluation" begin
    e = K.ExportEnv()
    K.addnode!(e,0,K.Node(K.Bound,0))
    K.addnode!(e,1,K.Node(K.Bound,0))
    ty = K.VSort(K.ZERO)
    s = K.Scope(K.bind(nothing,K.VVar(0,ty),ty),K.NOLEVELS,K.NOLEVELS)
    cache = K.CaptureCache(1)
    a,b = K.VNat(1),K.VNat(2)
    outer = K.capturedvalue(e,Int32(1),s,cache) do env,id,scope
        K.capturedvalue((args...)->b,env,Int32(2),scope,cache)
        a
    end
    @test outer === a
    @test K.capturedvalue((args...)->error("cache miss"),e,Int32(1),s,cache) === a
    @test length(cache.slots) == 1
    other = K.Scope(K.bind(nothing,K.VVar(0,ty),ty),K.NOLEVELS,K.NOLEVELS)
    @test K.capturedvalue((args...)->b,e,Int32(1),other,cache) === b
    K.clearcaptures!(cache)
    @test isempty(cache.slots)
    @test only(cache.keys) == 0 && isnothing(only(cache.results)) && isnothing(only(cache.bindings))
end

@testset "adjacent captures with colliding universe instances" begin
    e = K.ExportEnv(openvalues=K.CaptureCache(1))
    K.addnode!(e,0,K.Node(K.Bound,0))
    K.addnode!(e,1,K.Node(K.Bound,2))
    K.addnode!(e,2,K.Node(K.Pi,1,2))
    # Two references make this open Pi eligible for evaluation caching.
    K.addnode!(e,3,K.Node(K.App,3,3))
    prop = K.VSort(K.ZERO)
    one = K.universe!(e.universes,K.LSucc,K.ZERO)
    a,b = K.VConst(2,Int32[K.ZERO]),K.VConst(2,Int32[one])
    x,y = K.VVar(0,prop),K.VVar(0,prop)
    scope(inner,outer) = K.Scope(K.bind(K.bind(nothing,outer,prop),inner,prop),K.NOLEVELS,K.NOLEVELS)
    for (inner,outer) in ((a,x),(b,x),(b,y),(a,y),(a,x))
        pi = K.evaluate(e,Int32(3),scope(inner,outer))
        @test pi.dom === inner
        @test K.enter(e,pi,prop) === outer
    end
end

@testset "constructor disagreement in data fields" begin
    e = K.ExportEnv()
    constructor(i) = K.VConst(Int32(i),K.NOLEVELS)
    f,t,pair = constructor(1),constructor(2),constructor(3)
    e.datactors[1] = e.datactors[2] = (0,0)
    e.datactors[3] = (1,3)
    make(p,a,b) = K.VApp(K.VApp(K.VApp(pair,p),a),b)
    @test K.constructorclash(e,make(pair,f,t),make(pair,t,t),2)
    @test K.constructorclash(e,make(pair,f,t),make(pair,f,f),2)
    @test !K.constructorclash(e,make(f,t,t),make(t,t,t),2)
    @test !K.constructorclash(e,K.VApp(pair,f),K.VApp(pair,t),2)
    # Constructors of propositions and universe-polymorphic families that
    # may be propositions have no entry in the table.
    @test !K.constructorclash(e,constructor(4),constructor(5),2)
end

@testset "certified list indexing" begin
    fixture = read(joinpath(@__DIR__,"fixtures","list-rules.ndjson"),String)
    function checkindex(body)
        input = replace(fixture,body=>"get!Internal")
        env = K.readexport(K.checkgroup!,IOBuffer(input))
        list = env.parts[(Int32(1),"List")]
        env,env.parts[(list,"get!Internal")]
    end
    e,id = checkindex("kernelTestIndex")
    bad,badid = checkindex("kernelTestDefault")
    @test !haskey(bad.listrules,badid)
    r = e.listrules[id]
    @test r isa K.IndexRule
    e.fuel = e.betas = 10000
    us = Int32[K.ZERO]
    ty = K.VConst(first(e.nat),K.NOLEVELS)
    cons(x,xs) = K.applied(e,K.VConst(r.cons,us),(ty,x,xs))
    nil = K.applyval(e,K.VConst(r.nil,us),ty)
    head = K.VConst(id,us)
    fallback = K.VNat(17)
    index(xs,n) = K.applied(e,head,(ty,fallback,xs,K.VNat(n)))
    xs = cons(K.VNat(4),cons(K.VNat(9),nil))
    @test K.listindex(e,r,index(xs,0),head,false).value == 4
    @test K.listindex(e,r,index(xs,1),head,false).value == 9
    @test K.whnf(e,index(xs,3)).value == 17
    tail = K.VVar(0,K.applyval(e,K.VConst(e.parts[(Int32(1),"List")],us),ty))
    residual = K.listindex(e,r,index(cons(K.VNat(4),tail),2),head,false)
    @test residual.fn.arg === tail && residual.arg.value == 1
    @test isnothing(K.listindex(e,r,index(xs,4097),head,false))

    # Independent values prevent pointer identity from discharging the comparison.
    cells = K.VApp(K.VApp(K.VConst(r.cons,us),ty),K.VNat(4))
    chain(n) = foldl((xs,_)->K.VApp(cells,xs),1:n;init=nil)
    e.fuel = e.betas = 100_000
    @test K.compareval(e,chain(1500),chain(1500),0)
end

@testset "cancel successors in natural comparisons" begin
    e = K.ExportEnv()
    e.nat = (Int32(1),Int32(2),Int32(3))
    e.fuel = e.betas = 1000
    add,le,eq = (K.VConst(Int32(i),K.NOLEVELS) for i in 4:6)
    e.native[add.name] = :add
    e.native[le.name] = :ble
    e.native[eq.name] = :beq
    e.declarations[add.name] = K.Declaration(K.NOLEVELS,Int32(1),Int32(0))
    x = K.VVar(0,K.VConst(e.nat[1],K.NOLEVELS))
    call(f,a,b) = K.VApp(K.VApp(f,a),b)
    offset(n) = call(add,x,K.VNat(n))
    for op in (le,eq)
        forward = K.nativevalue(e,call(op,K.VNat(2^32),offset(2048)))
        @test forward.head === op && forward.arg === x && forward.fn.arg.value == 2^32-2048
        back = K.nativevalue(e,call(op,offset(2048),K.VNat(2048)))
        @test back.head === op && back.fn.arg === x && back.arg.value == 0
    end
    @test isnothing(K.nativevalue(e,call(le,K.VNat(10),offset(20))))
    unknown = K.VConst(Int32(7),K.NOLEVELS)
    e.declarations[unknown.name] = K.Declaration(K.NOLEVELS,Int32(1),Int32(0))
    @test isnothing(K.nativevalue(e,call(eq,K.VNat(10),call(unknown,x,K.VNat(5)))))
end

@testset "failed probes stay local to optional comparison" begin
    ty = K.VSort(K.ZERO)
    f = K.VVar(0,ty)
    a,b = K.VApp(f,K.VNat(1)),K.VApp(f,K.VNat(1))
    function checkhit(speculative,epoch,depth,proofs; parametersfirst=false,fuel=1000)
        e = K.ExportEnv()
        e.fuel = e.betas = fuel
        e.speculative = speculative
        e.probeepoch = epoch
        e.probeparametersfirst = parametersfirst
        slot = 1+Int((K.applicationhash(a) ⊻ bitrotate(K.applicationhash(b),17)) & UInt(length(e.probemisses)-1))
        e.probemisses[slot] = K.ProbeMiss(a,b,1,UInt64(7),1000,true,false)
        K.compareval(e,a,b,depth;proofs)
    end
    @test !checkhit(true,7,1,true)
    @test checkhit(false,7,1,true)
    @test checkhit(true,8,1,true)
    @test checkhit(true,7,2,true)
    @test checkhit(true,7,1,false)
    @test checkhit(true,7,1,true; parametersfirst=true)
    @test checkhit(true,7,1,true; fuel=1001)
end

@testset "partially unfolded natural addition" begin
    # leanexport Init -- Nat.add Nat.ble
    path = joinpath(@__DIR__,"fixtures","nat-add-ble.ndjson")
    e = open(io -> K.readexport(K.checkgroup!,io),path)
    nat = K.VConst(e.nat[1],K.NOLEVELS)
    add = K.VConst(e.parts[(nat.name,"add")],K.NOLEVELS)
    @test e.native[add.name] === :add
    x,y = K.VVar(0,nat),K.VVar(1,nat)
    app(f,a,b) = K.VApp(K.VApp(f,a),b)
    body = K.unfold(e,K.unfold(e,app(add,x,y)))
    p = body.head
    rec = K.whnf(e,p.source)
    make(prefix,index,n) = K.VApp(K.VProj(p.name,index,K.VApp(prefix,K.VNat(n))),x)
    offset = make(rec.fn,p.index,2047)
    @test K.projectedoffset(e,offset) == 2047
    @test isnothing(K.projectedoffset(e,make(rec.fn,p.index+1,2047)))
    @test isnothing(K.projectedoffset(e,make(K.VApp(rec.fn.fn,x),p.index,2047)))
    # Keep the compact comparison at its original head and preserve order.
    succ = K.VConst(e.nat[3],K.NOLEVELS)
    le = K.VConst(e.parts[(nat.name,"ble")],K.NOLEVELS)
    @test e.native[le.name] === :ble
    term = K.VApp(succ,offset)
    for (left,right) in ((K.VNat(4096),term),(term,K.VNat(4096)))
        result = K.nativevalue(e,app(le,left,right))
        @test result.head === le
        if left === term
            @test result.fn.arg === x && result.arg.value == 2048
        else
            @test result.arg === x && result.fn.arg.value == 2048
        end
    end
    @test isnothing(K.nativevalue(e,app(le,K.VNat(100),term)))
end

@testset "universe substitutions in expression caches" begin
    e = K.ExportEnv()
    one = K.universe!(e.universes,K.LSucc,K.ZERO)
    u = K.universe!(e.universes,K.LParam,Int32(17))
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,1,K.Node(K.SortTerm,u))
    K.addnode!(e,2,K.Node(K.Pi,1,1))
    K.addnode!(e,3,K.Node(K.Pi,1,2))
    push!(e.arguments,Int32[u])
    K.addnode!(e,4,K.Node(K.ConstTerm,1,2))
    @test getproperty.(e.facts,:leveldependent) == [false,true,false,true,true]

    low = K.Scope(nothing,Int32[17],Int32[K.ZERO])
    high = K.Scope(nothing,Int32[17],Int32[one])
    @test K.evaluate(e,Int32(3),low) === K.evaluate(e,Int32(3),high)
    a,b = K.evaluate(e,Int32(4),low),K.evaluate(e,Int32(4),high)
    @test K.enter(e,a,K.VSort(K.ZERO)).level == K.ZERO
    @test K.enter(e,b,K.VSort(K.ZERO)).level == one
    @test !K.fastsame(e,a,b,6)
    @test K.infer(e,Int32(4),low) != K.infer(e,Int32(4),high)
    @test_throws K.Verdict K.infer(e,Int32(4),K.Scope(nothing,K.NOLEVELS,K.NOLEVELS))
end

@testset "open lambda types shared after checking" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 2000
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,1,K.Node(K.Bound,1))
    K.addnode!(e,2,K.Node(K.Lam,1,2))
    K.addnode!(e,3,K.Node(K.Pi,1,1))
    id = Int32(3)
    K.use!(e,id)
    K.use!(e,id)
    prop = K.VSort(K.ZERO)
    x = K.VVar(0,prop)
    scope(v) = K.Scope(K.bind(nothing,v,v.ty),K.NOLEVELS,K.NOLEVELS)
    first,second = scope(x),scope(x)
    expected = K.evaluate(e,Int32(4),first)
    K.checkterm(e,id,first,expected)
    cached = K.captureget(e.opentypes,K.capturekey(e,id,second,e.opentypes)...)
    @test cached isa K.VBinder
    @test K.infer(e,id,second) === cached
    other = scope(K.VVar(0,K.VSort(K.universe!(e.universes,K.LSucc,K.ZERO))))
    @test_throws K.Verdict K.checkterm(e,id,other,expected)
end

@testset "bound operands in applications" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 1000
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm,K.ZERO))
    arrow = node(K.Node(K.Pi,prop,prop))
    f = node(K.Node(K.Bound,0))
    x = node(K.Node(K.Bound,1))
    fx = node(K.Node(K.App,f,x))
    @test e.nodes[fx].b == x && e.nodes[fx].c == 2
    @test e.nodes[node(K.Node(K.App,f,prop))].c == 0
    empty = K.Scope(nothing,K.NOLEVELS,K.NOLEVELS)
    ft = K.evaluate(e,arrow,empty)
    fn = K.VVar(1,ft)
    v = K.VVar(0,K.VSort(K.ZERO))
    scope(arg) = K.rescope(empty,K.bind(K.bind(nothing,arg,arg.ty),fn,ft))
    @test K.evaluate(e,fx,scope(v)).arg === v
    @test K.infer(e,fx,scope(v)) == v.ty
    wrong = K.VVar(0,K.VSort(K.universe!(e.universes,K.LSucc,K.ZERO)))
    @test_throws K.Verdict K.infer(e,fx,scope(wrong))
    @test_throws K.Verdict K.infer(e,fx,K.rescope(empty,K.bind(nothing,fn,ft)))
end

@testset "open binder capture and cache eviction" begin
    e = K.ExportEnv(openvalues=K.CaptureCache(1))
    e.fuel = e.betas = 2000
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,1,K.Node(K.Bound,1))
    K.addnode!(e,2,K.Node(K.Pi,1,2))
    id = Int32(3)
    prop = K.VSort(K.ZERO)
    x = K.VVar(0,prop)
    scope(v,t) = K.Scope(K.bind(nothing,v,t),K.NOLEVELS,K.NOLEVELS)
    a = K.evaluate(e,id,scope(x,prop))
    @test e.facts[id].uses < 2
    @test K.evaluate(e,id,scope(x,prop)) === a
    @test K.evaluate(e,id,scope(K.VVar(0,prop),prop)) !== a
    @test K.evaluate(e,id,scope(x,K.VSort(K.universe!(e.universes,K.LSucc,K.ZERO)))) !== a

    root = K.Scope(nothing,K.NOLEVELS,K.NOLEVELS)
    suspended = K.Delayed(e,Int32(1),root,nothing)
    saved = K.evaluate(e,id,scope(suspended,prop))
    @test K.evaluate(e,id,scope(suspended,prop)) === saved
    @test K.evaluate(e,id,scope(K.Delayed(e,Int32(1),root,nothing),prop)) !== saved

    f = K.applyval(e,x,x)
    for i in 1:4097
        e.delayed[(Int32(i),Int32(1))] = x
    end
    K.trimcache!(e)
    @test get(e.delayed,(Int32(4097),Int32(1)),nothing) === x
    @test K.applyval(e,x,x) === f
    K.resetgroupcache!(e)
    @test isempty(e.delayed)
    @test K.applyval(e,x,x) !== f
    @test isempty(e.openvalues.slots)
end

@testset "equivalence links are cleared between rule installations" begin
    e = K.ExportEnv()
    z = K.VSort(K.ZERO)
    f = K.VVar(0,z)
    a = K.VApp(f,K.VNat(1))
    b = K.VApp(f,K.VNat(1))
    c = K.VApp(f,K.VNat(1))
    @test K.compareval(e,a,b,1)
    @test K.compareval(e,b,c,1)
    @test K.equivroot(a) === c
    K.resetgroupcache!(e)
    @test K.equivroot(a) === a
    @test K.equivroot(b) === b
    @test isempty(e.equalvalues)
end

@testset "application cache fingerprint collisions" begin
    e = K.ExportEnv(applications=Union{Nothing,K.Value}[nothing])
    dom = K.VSort(K.ZERO)
    f,x,y = (K.VVar(i,dom) for i in 1:3)
    app = K.applyval(e,f,x)
    @test K.applyval(e,f,x) === app
    # Force a matching fingerprint on the wrong pair.
    e.applications[1] = K.VApp(f,y)
    corrected = K.applyval(e,f,x)
    @test corrected.fn === f && corrected.arg === x
    @test e.appslots == [1]
    K.resetgroupcache!(e)
    @test e.apphashes == [0] && isnothing(e.applications[1])
    @test K.applyval(e,f,x) !== corrected

    scope = K.Scope(nothing,K.NOLEVELS,K.NOLEVELS)
    arg = K.Delayed(e,Int32(1),scope,nothing)
    other = K.Delayed(e,Int32(1),scope,nothing)
    outer = K.applyval(e,corrected,arg)
    @test K.applyval(e,corrected,arg) === outer
    e.applications[1] = K.VApp(corrected,other)
    @test K.applyval(e,corrected,arg).arg === arg
end

@testset "reapply short and wide argument spines" begin
    e = K.ExportEnv()
    ty = K.VSort(K.ZERO)
    f,g = K.VVar(0,ty),K.VVar(1,ty)
    for n in (1,32,33,1024)
        args = K.Value[K.VVar(i,ty) for i in 1:n]
        original = foldl(K.VApp,args;init=f)
        h, actual = K.spine(K.applyspine(e,g,original))
        @test h === g
        @test length(actual) == n && all(x === y for (x,y) in zip(actual,args))
    end
end

@testset "lexical binding lookup" begin
    dom = K.VSort(K.ZERO)
    stack = K.Binding[]
    for i in 1:160
        outer = isempty(stack) ? nothing : last(stack)
        push!(stack,K.bind(outer,K.VVar(i,dom),dom))
    end
    @test isnothing(K.outerbinding(first(stack)))
    @test all(K.outerbinding(stack[i]) === stack[i-1] for i in 2:length(stack))
    @test all(K.lookup(last(stack),i) === stack[end-i] for i in 0:159)
    @test_throws K.Verdict K.lookup(last(stack),160)
    @test_throws K.Verdict K.lookup(nothing,0)
end

@testset "universe substitution in child scopes" begin
    env = K.ExportEnv()
    level = K.universe!(env.universes,K.LSucc,K.ZERO)
    param = K.universe!(env.universes,K.LParam,Int32(2))
    root = K.Scope(nothing,Int32[2],Int32[level])
    child = K.rescope(root,K.bind(nothing,K.VSort(level),K.VSort(level)))
    sibling = K.rescope(root,nothing)
    @test child.sub === sibling.sub === root.sub
    @test K.instantiate(env.universes,param,child) == level
    @test K.substid!(env,child) == K.substid!(env,sibling)
    K.localremember!(child,:evaluated,Int32(1),K.VSort(level))
    @test isnothing(K.localcached(sibling,:evaluated,Int32(1)))
    # The second distinct key uses the dictionary in this local cache.
    variable = K.VVar(0,K.VSort(level))
    K.localremember!(child,:evaluated,Int32(2),variable)
    @test K.localcached(child,:evaluated,Int32(2)) === variable
    K.localremember!(child,:evaluated,Int32(2),K.VNat(7))
    @test K.localcached(child,:evaluated,Int32(2)) === K.VNat(7)
    @test K.localcached(child,:evaluated,Int32(1)) === K.VSort(level)
    @test isnothing(K.localcached(child,:evaluated,Int32(3)))
    other = K.Scope(nothing,Int32[2],Int32[K.ZERO])
    @test K.substid!(env,other) != K.substid!(env,child)
    @test K.instantiate(env.universes,param,other) == K.ZERO
    rebound = K.rescope(other,child.ctx)
    for field in (:evaluated,:checked,:delayed)
        K.localremember!(child,field,Int32(1),K.VSort(level))
        @test isnothing(K.localcached(rebound,field,Int32(1)))
        K.localremember!(rebound,field,Int32(1),K.VSort(K.ZERO))
        @test K.localcached(rebound,field,Int32(1)) === K.VSort(K.ZERO)
        @test isnothing(K.localcached(child,field,Int32(1)))
    end
end

@testset "projection through a reducible constructor telescope" begin
    e = K.ExportEnv()
    e.betas = e.fuel = 1000
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm,K.ZERO))
    type = node(K.Node(K.SortTerm,K.universe!(e.universes,K.LSucc,K.ZERO)))
    box,ctor,alias = Int32[2,3,4]
    boxnode = node(K.Node(K.ConstTerm,box,1))
    refalias = node(K.Node(K.ConstTerm,alias,1))
    firstfield = node(K.Node(K.Bound,0))
    pi(a,b) = node(K.Node(K.Pi,a,b))
    # The dependent second field has the type chosen by the first field.
    ty = pi(type,pi(firstfield,boxnode))
    e.declarations[box] = K.Declaration(K.NOLEVELS,type,0)
    e.declarations[alias] = K.Declaration(K.NOLEVELS,type,ty)
    e.declarations[ctor] = K.Declaration(K.NOLEVELS,refalias,0)
    e.structures[box] = K.StructInfo(ctor,0,2,false,false)
    family = K.VConst(box,K.NOLEVELS)
    major = K.VVar(0,family)
    @test K.projectiontype(e,box,0,major,family) isa K.VSort
    t = K.projectiontype(e,box,1,major,family)
    @test t isa K.VProj && t.source === major && t.index == 0
    e.declarations[ctor] = K.Declaration(K.NOLEVELS,prop,0)
    @test_throws K.Verdict K.projectiontype(e,box,0,major,family)
end

@testset "projection past unused data with a saturated capture mask" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 100_000
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm,K.ZERO))
    type = node(K.Node(K.SortTerm,K.universe!(e.universes,K.LSucc,K.ZERO)))
    pi(a,b) = node(K.Node(K.Pi,a,b))
    bound(i) = node(K.Node(K.Bound,i))
    box,ctor = Int32[2,3]
    family = node(K.Node(K.ConstTerm,box,1))
    far = bound(64)
    @test e.facts[far].mask == 0
    @test e.facts[pi(prop,far)].mask == UInt64(1) << 63
    both = node(K.Node(K.App,bound(0),far))
    @test e.facts[both].mask == 1 && K.usesbound(e,both,64)
    deep = bound(66)
    for _ in 1:65
        deep = pi(prop,deep)
    end
    # Under P : Prop and X : Type, the proof field only refers to P.
    body = pi(deep,node(K.Node(K.App,family,bound(2))))
    @test isodd(e.facts[body].mask) && !K.usesbound(e,body,0)
    # Repeated references to one subexpression must not expand it into a tree.
    shared = body
    for _ in 1:36
        shared = node(K.Node(K.App,shared,shared))
    end
    @test !K.usesbound(e,shared,0) && K.usesbound(e,shared,1)
    e.declarations[box] = K.Declaration(K.NOLEVELS,pi(prop,prop),0)
    e.declarations[ctor] = K.Declaration(K.NOLEVELS,pi(prop,pi(type,body)),0)
    e.structures[box] = K.StructInfo(ctor,1,2,false,false)
    param = K.VVar(0,K.VSort(K.ZERO))
    ty = K.VApp(K.VConst(box,K.NOLEVELS),param)
    field = K.projectiontype(e,box,1,K.VVar(1,ty),ty)
    @test field isa K.VBinder && K.valuesort(e,field) == K.ZERO
    # When the proof field really uses X, projection must still fail.
    predicate = pi(type,prop)
    dependent = node(K.Node(K.App,bound(1),bound(0)))
    body = pi(dependent,node(K.Node(K.App,family,bound(2))))
    e.declarations[box] = K.Declaration(K.NOLEVELS,pi(predicate,prop),0)
    e.declarations[ctor] = K.Declaration(K.NOLEVELS,pi(predicate,pi(type,body)),0)
    predty = K.evaluate(e,predicate,K.Scope(nothing,K.NOLEVELS,K.NOLEVELS))
    ty = K.VApp(K.VConst(box,K.NOLEVELS),K.VVar(0,predty))
    @test_throws K.Verdict K.projectiontype(e,box,1,K.VVar(1,ty),ty)
end

@testset "congruence under distinct substitutions" begin
    e = K.ExportEnv()
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm,K.ZERO))
    parameter = Int32(17)
    u = K.universe!(e.universes,K.LParam,parameter)
    one = K.universe!(e.universes,K.LSucc,K.ZERO)
    push!(e.arguments,Int32[u])
    name = Int32(2)
    e.declarations[name] = K.Declaration(Int32[parameter],prop,0)
    left = node(K.Node(K.ConstTerm,name,2))
    right = node(K.Node(K.ConstTerm,name,2))
    low = K.Scope(nothing,Int32[parameter],Int32[K.ZERO])
    high = K.Scope(nothing,Int32[parameter],Int32[one])
    var = node(K.Node(K.Bound,0))
    dom = K.VSort(one)
    scope = K.rescope(low,K.bind(nothing,K.Delayed(e,left,low,nothing),dom))
    @test K.sameopenexpr(e,left,low,right,low,4)
    @test !K.sameopenexpr(e,left,low,right,high,4)
    @test K.sameopenexpr(e,var,scope,left,low,4)
    @test !K.sameopenexpr(e,left,high,var,scope,4)
end

@testset "conversion of suspended application spines" begin
    e = K.ExportEnv()
    node(n) = (K.addnode!(e,length(e.nodes),n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm,K.ZERO))
    ty = prop
    for _ in 1:7
        ty = node(K.Node(K.Pi,prop,ty))
    end
    root = K.Scope(nothing,K.NOLEVELS,K.NOLEVELS)
    dom = K.VSort(K.ZERO)
    fn = K.evaluate(e,ty,root)
    ctx = K.bind(K.bind(nothing,K.VVar(0,fn),fn),K.VVar(1,dom),dom)
    left = K.rescope(root,ctx)
    right = K.rescope(root,K.bind(ctx,K.VVar(2,dom),dom))
    function spine(offset)
        term = node(K.Node(K.Bound,offset+1))
        arg = node(K.Node(K.Bound,offset))
        for _ in 1:7
            term = node(K.Node(K.App,term,arg))
        end
        term
    end
    a = K.Delayed(e,spine(0),left,nothing)
    b = K.Delayed(e,spine(1),right,nothing)
    @test K.compareval(e,a,b,3)
    @test isnothing(a.result) && isnothing(b.result)

    arg = node(K.Node(K.Bound,0))
    apply = node(K.Node(K.App,node(K.Node(K.Bound,1)),arg))
    partial = K.evaluate(e,apply,left)
    partialtype = K.enter(e,fn,ctx.val)
    extended = K.rescope(left,K.bind(ctx,partial,partialtype))
    other = K.rescope(root,K.bind(ctx.link,K.VVar(2,dom),dom))
    @test K.sameopenexpr(e,arg,extended,apply,left,8)
    @test !K.sameopenexpr(e,arg,extended,apply,other,8)
end

@testset "comparison order inside bounded probes" begin
    e = K.ExportEnv()
    e.switchfuel = 10_000
    for (fuel,retry,expected) in ((20_000,false,false),(9_000,false,true),(20_000,true,true))
        e.fuel = e.betas = fuel
        e.parametersfirst = retry
        nested = K.speculate(e) do outer
            K.speculate(inner -> K.parametersfirst(inner),outer)
        end
        @test nested == expected
        @test e.parametersfirst == retry && !e.speculative && !e.probeparametersfirst
        @test e.fuel == e.betas == fuel
    end
    e.fuel = e.betas = 400
    e.parametersfirst = false
    e.probelimit = 64
    @test K.speculate(env -> (env.fuel,env.betas),e) == (64,128)
    @test e.fuel == e.betas == 400
    @test !K.speculate(env -> K.decline("conversion step limit"),e)
    @test !e.parametersfirst && !e.speculative && !e.probeparametersfirst
end

@testset "failed congruence respects the argument mask" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 10000
    f = K.VVar(0, K.VSort(K.ZERO))
    left = K.VApp(f, K.VNat(0))
    right = K.VApp(f, K.VNat(1))
    @test !K.probecongruence(e, left, right, 1, UInt64(0))
    @test !K.probecongruence(e, left, right, 1, UInt64(0))
    @test K.probecongruence(e, left, right, 1, UInt64(1))
end

@testset "parameter-first congruence checks proof dependencies" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 1000
    prop = K.VSort(K.ZERO)
    p,q = K.VVar(0,prop),K.VVar(1,prop)
    K.addnode!(e,0,K.Node(K.Bound,0))
    function proof(t,k)
        s = K.Scope(K.bind(nothing,K.VVar(k,t),t),K.NOLEVELS,K.NOLEVELS)
        K.Delayed(e,Int32(1),s,nothing)
    end
    x,y,z = proof(p,2),proof(p,3),proof(q,4)
    K.addnode!(e,1,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,2,K.Node(K.Pi,1,2))
    K.addnode!(e,3,K.Node(K.Pi,2,3))
    root = K.Scope(nothing,K.NOLEVELS,K.NOLEVELS)
    fn = K.VVar(5,K.evaluate(e,Int32(4),root))
    app(t,h) = K.VApp(K.VApp(fn,t),h)
    mask = UInt64(2)
    @test K.sameargs(e,app(p,x),app(p,y),6,mask)
    @test !K.sameargs(e,app(p,x),app(q,z),6,mask)
    @test all(v->isnothing(v.result),(x,y,z))
end

@testset "large declarations restore the open evaluation cache" begin
    e = K.ExportEnv()
    previous = e.openvalues
    for id in 0:32767
        K.addnode!(e,id,K.Node(K.SortTerm,K.ZERO))
    end
    @test_throws K.Verdict K.checkdecl!(e,"thm",Dict("isUnsafe"=>true))
    @test e.openvalues === previous
end

@testset "parameterized nested recursors" begin
    path = joinpath(@__DIR__,"fixtures","param-tree.ndjson")
    @test K.check(path) > 0
    rows = readlines(path)
    i = only(findall(line -> startswith(line,"{\"inductive\":") && occursin("\"numNested\":1",line),rows))
    d = K.readjson(rows[i])["inductive"]
    d["recs"][1]["numParams"] = 0
    rows[i] = fixturejson(Dict("inductive"=>d))
    @test verdict(join(rows,"\n")) == 1
end

@testset "inductive index telescope behind a definition" begin
    path = joinpath(@__DIR__,"fixtures","indexed-alias.ndjson")
    @test K.check(path) > 0
    rows = readlines(path)
    i = only(findall(line -> startswith(line,"{\"inductive\":"),rows))
    d = K.readjson(rows[i])["inductive"]
    d["types"][1]["numIndices"] += 1
    rows[i] = fixturejson(Dict("inductive"=>d))
    @test verdict(join(rows,"\n")) == 1
end

@testset "mutual recursors with nested containers and indices" begin
    path = joinpath(@__DIR__,"fixtures","mutual-tree.ndjson")
    @test K.check(path) > 0
    env = open(path) do io
        K.readexport(K.checkgroup!,io)
    end
    owner = env.parts[(Int32(1),"WithWrappedProof")]
    ctor = env.parts[(owner,"mk")]
    @test env.proofargs[ctor] == 0x02
    rows = readlines(path)
    groups = findall(rows) do row
        startswith(row,"{\"inductive\":") && length(K.readjson(row)["inductive"]["types"]) == 2
    end
    @test length(groups) == 2
    for i in groups
        tampered = copy(rows)
        d = K.readjson(rows[i])["inductive"]
        d["recs"][1]["numMotives"] -= 1
        tampered[i] = fixturejson(Dict("inductive"=>d))
        @test verdict(join(tampered,"\n")) == 1
    end
end

@testset "parallel workers verify every theorem body" begin
    rows = [
        HEADER,
        """{"in":1,"str":{"pre":0,"str":"P"}}""",
        """{"in":2,"str":{"pre":0,"str":"p"}}""",
        """{"in":3,"str":{"pre":0,"str":"a"}}""",
        """{"in":4,"str":{"pre":0,"str":"b"}}""",
        """{"ie":0,"sort":0}""",
        """{"axiom":{"name":1,"type":0,"levelParams":[]}}""",
        """{"ie":1,"const":{"name":1,"us":[]}}""",
        """{"axiom":{"name":2,"type":1,"levelParams":[]}}""",
        """{"ie":2,"const":{"name":2,"us":[]}}""",
        """{"thm":{"name":3,"type":1,"value":2,"levelParams":[]}}""",
        """{"ie":3,"const":{"name":3,"us":[]}}""",
        """{"thm":{"name":4,"type":1,"value":3,"levelParams":[]}}""",
    ]
    good = collect(codeunits(join(rows,"\n")))
    @test K.checkpartition(good,1,2) == K.checkpartition(good,2,2) == 4
    theorem = K.readjson(rows[end])["thm"]
    theorem["value"] = 1
    rows[end] = fixturejson(Dict("thm"=>theorem))
    bad = collect(codeunits(join(rows,"\n")))
    @test K.checkpartition(bad,1,2) == 4
    @test_throws K.Verdict K.checkpartition(bad,2,2)
    if Threads.nthreads() >= 2
        mktemp() do path,io
            write(io,bad)
            flush(io)
            @test_throws K.Verdict K.check(path; jobs=2)
        end
    end
end

@testset "early proof irrelevance checks proposition types" begin
    e = K.ExportEnv()
    e.fuel = e.betas = 10000
    prop = K.VSort(K.ZERO)
    p,q = K.VVar(0,prop),K.VVar(1,prop)
    a,b,c = K.VVar(2,p),K.VVar(3,p),K.VVar(4,q)
    @test K.knownproofhead(e,a)
    @test !K.knownproofhead(e,p)
    @test K.compareval(e,a,b,5)
    @test !K.compareval(e,a,c,5)
end

@testset "proof applications can be compared without forcing" begin
    e = K.ExportEnv(valuedomains=K.ValueTypes())
    e.fuel = e.betas = 10000
    nolevels = Int32[]
    scope = K.Scope(nothing,nolevels,nolevels)
    constnode(name) = K.Node(K.ConstTerm,name,1)
    for node in (K.Node(K.SortTerm,K.ZERO),constnode(2),constnode(3),
                 K.Node(K.Pi,2,2),K.Node(K.Pi,3,3),
                 constnode(4),constnode(5),constnode(6),constnode(7),constnode(8),
                 K.Node(K.App,6,9),K.Node(K.App,7,9),K.Node(K.App,8,10))
        K.addnode!(e,length(e.nodes),node)
    end
    for (name,ty) in zip(Int32(2):Int32(8),Int32[1,1,4,4,5,2,3])
        e.declarations[name] = K.Declaration(nolevels,ty,Int32(0))
    end
    union!(e.proofheads,4:8)
    a,b,c = (K.delay(e,Int32(i),scope) for i in 11:13)
    @test K.compareval(e,a,b,0)
    @test !K.compareval(e,a,c,0)
    @test K.compareval(e,a,K.VConst(Int32(7),nolevels),0)
    @test !K.compareval(e,a,K.VConst(Int32(8),nolevels),0)
    @test all(v->isnothing(v.result),(a,b,c))
end

@testset "relevance retains dependent domains" begin
    e = K.ExportEnv()
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    K.addnode!(e,1,K.Node(K.Bound,0))
    K.addnode!(e,2,K.Node(K.Bound,1))
    K.addnode!(e,3,K.Node(K.Lam,3,2))
    K.addnode!(e,4,K.Node(K.Lam,1,4))
    K.addnode!(e,5,K.Node(K.Lam,1,5))
    @test K.irrelevantargs(e,6) == (UInt64(0b010),UInt8(3))
end

@testset "projection comparison reuses the selected constructor fields" begin
    e = K.ExportEnv()
    ctor = Int32(2)
    family = Int32(3)
    e.declarations[ctor] = K.Declaration(Int32[],Int32(0),Int32(0))
    e.structures[family] = K.StructInfo(ctor,0,2,false,false)
    head = K.VConst(ctor,K.NOLEVELS)
    project(x,y) = K.VProj(family,0,K.VApp(K.VApp(head,K.VNat(x)),K.VNat(y)))
    left,right,different = project(4,2),project(4,3),project(5,2)
    e.fuel = e.betas = 10_000
    @test K.projectioneq(e,left,right,0)
    @test left.normal === K.VNat(4)
    @test right.normal === K.VNat(4)
    @test !K.projectioneq(e,left,different,0)
end

@testset "bounded conversion retrial" begin
    e = K.ExportEnv()
    K.addnode!(e,0,K.Node(K.SortTerm,K.ZERO))
    id = Int32(2)
    e.declarations[id] = K.Declaration(Int32[],Int32(0),Int32(1))
    alias = K.VConst(id,Int32[])
    prop = K.VSort(K.ZERO)
    type = K.VSort(K.universe!(e.universes,K.LSucc,K.ZERO))

    e.fuel = 0
    @test_throws K.Verdict K.compareval(e,alias,prop,0;proofs=false)

    e.retryconversion = true
    previous = (e.probelimit,e.switchfuel,e.convlimit,e.parametersfirst,e.forwardcongruence)
    @test K.compareval(e,alias,prop,0;proofs=false)
    @test !e.retryconversion
    @test (e.probelimit,e.switchfuel,e.convlimit,e.parametersfirst,e.forwardcongruence) == previous
    @test e.convdepth == 0

    e.fuel = 0
    e.retryconversion = true
    @test_throws K.Verdict K.compareval(e,alias,type,0;proofs=false)
    @test !e.retryconversion
    @test (e.probelimit,e.switchfuel,e.convlimit,e.parametersfirst,e.forwardcongruence) == previous
    @test e.convdepth == 0
end
