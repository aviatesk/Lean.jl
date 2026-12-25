@testset "repeated declarations still validate their own metadata" begin
    x = Export()
    a, b, c = (name!(x, n) for n in ("a", "b", "c"))
    prop = esort!(x, 0)
    ty = esort!(x, lsucc!(x, 0))
    def!(x, a, ty, prop)
    def!(x, b, ty, prop)
    def!(x, c, ty, econst!(x, b))
    @test verdict(x) == 0
    def!(x, a, ty, prop)
    @test verdict(x) == 1

    x = Export()
    a, b = (name!(x, n) for n in ("a", "b"))
    prop = esort!(x, 0)
    ty = esort!(x, lsucc!(x, 0))
    def!(x, a, ty, prop)
    thm!(x, b, ty, prop)
    @test verdict(x) == 1
end

@testset "repeated bodies require the same universe parameters" begin
    x = Export()
    u, v, a, b = (name!(x, n) for n in ("u", "v", "a", "b"))
    level = lparam!(x, u)
    ty, body = esort!(x, lsucc!(x, level)), esort!(x, level)
    def!(x, a, ty, body; params = [u])
    @test verdict(x) == 0
    def!(x, b, ty, body; params = [v])
    @test verdict(x) == 1
end

@testset "closed and scoped results are kept apart" begin
    e = K.ExportEnv()
    K.storekey!(e.closed, UInt64(7), UInt64(11))
    K.storekey!(e.insts, UInt64(7), UInt64(13))
    @test K.fetchkey(e.closed, UInt64(7)) == 11
    @test K.fetchkey(e.insts, UInt64(7)) == 13
    K.emptystore!(e)
    @test K.fetchkey(e.closed, UInt64(7)) == 0
    @test K.fetchkey(e.insts, UInt64(7)) == 0
end

@testset "successful declaration checks survive handle recycling" begin
    x = Export()
    a, b = name!(x, "a"), name!(x, "b")
    prop = esort!(x, 0)
    ty = esort!(x, lsucc!(x, 0))
    def!(x, a, ty, prop)
    def!(x, b, ty, prop)
    costs = Int[]
    K.readexport(IOBuffer(exporttext(x))) do e, kind, data
        K.emptystore!(e)
        K.checkdecl!(e, kind, data)
        push!(costs, K.FIRST_STEPS - e.fuel)
        return nothing
    end
    @test first(costs) > 0
    @test last(costs) == 0
end

@testset "declaration boundary clears checking state" begin
    e = K.ExportEnv()
    K.storekey!(e.closed, UInt64(9), UInt64(4))
    e.depth, e.fuel, e.expensive, e.probefuel = 5, 0, true, 3
    push!(e.stack, K.Value(3))
    push!(e.exprstack, Int32(4))
    K.startdeclaration!(e)
    @test K.fetchkey(e.closed, UInt64(9)) == 4
    @test e.depth == 0
    @test e.fuel == K.FIRST_STEPS
    @test !e.expensive
    @test e.probefuel == -1
    @test length(e.stack) == 0
    @test length(e.exprstack) == 0
end

@testset "direct-mapped caches replace colliding entries" begin
    t = K.Table{K.ScopeSlot}(8)
    first = UInt64(1)
    second = UInt64(2)
    while (K.scopehash(second) & t.mask) != (K.scopehash(first) & t.mask)
        second += 1
    end
    K.storekey!(t, first, 17)
    K.storekey!(t, second, 19)
    @test K.fetchkey(t, first) == 0
    @test K.fetchkey(t, second) == 19
    K.clear!(t)
    @test K.fetchkey(t, second) == 0
    K.release!(t)
end

@testset "conversion verdicts keep both handles" begin
    e = K.ExportEnv()
    t = e.failures
    values = (K.NONE, K.Value(1), K.Value(typemax(Int32)))
    keys = [K.PairKey(a, b) for a in values for b in values]
    for (i, key) in enumerate(keys)
        K.storeflag!(t, key, isodd(i))
    end
    for (i, key) in enumerate(keys)
        @test K.fetchflag(t, key) == Int(isodd(i))
    end
    K.clear!(t)
    @test all(key -> K.fetchflag(t, key) == -1, keys)
end

@testset "sibling binders share a local and nested binders never do" begin
    e = K.ExportEnv()
    sort, prop = K.mksort(e, K.ZERO), K.mksort(e, K.universe!(e.universes, K.LSucc, K.ZERO))
    x = K.openbinder!(e, sort)
    y = K.openbinder!(e, prop)
    @test K.openbinder!(e, sort) != x
    e.depth = 0
    @test K.openbinder!(e, prop) == y
    @test K.openbinder!(e, sort) == x
    e.depth = 0
    # Past the recorded scope the depth names a local, still apart from every open one.
    opened = [K.openbinder!(e, sort) for _ in 1:(K.SCOPE_LIMIT + 3)]
    @test allunique(opened)
end

@testset "emptying the store severs all semantic handles" begin
    e = K.ExportEnv()
    dom = K.mksort(e, K.ZERO)
    localvar = K.openbinder!(e, dom)
    @test localvar != dom
    @test e.count > e.base
    K.emptystore!(e)
    @test e.count == e.base
    @test e.nenvs == e.base
    @test e.nargs == K.argstart(e)
    @test isempty(e.bignats)
    sort = K.mksort(e, K.ZERO)
    @test K.mksort(e, K.ZERO) == sort
end
