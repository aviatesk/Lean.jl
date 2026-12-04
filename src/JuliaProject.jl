module JuliaProject

using JSON
using SHA
using PrecompileTools: @compile_workload

struct Verdict <: Exception
    code::Int
    message::String
end
Base.showerror(io::IO, e::Verdict) = print(io, e.message)
reject(message) = throw(Verdict(1, message))
decline(message) = throw(Verdict(2, message))
abstract type Value end

include("levels.jl")
include("export.jl")
include("nbe.jl")
include("inductive.jl")
include("nested.jl")
include("quotient.jl")
include("numerals.jl")
include("listops.jl")
include("primitive_signatures.jl")

function checkgroup!(env,kind,data,checkbody=true)
    checkdecl!(env,kind,data,checkbody)
    if kind == "inductive"
        for id in groupnames(env,kind,data)
            recordtelescope!(env,id)
        end
    else
        recordtelescope!(env,name(env,data["name"]))
    end
    matchprimitive!(env,kind,data)
end

function check(io::IO)
    checked = Ref(0)
    readexport(io) do env, kind, data
        checkgroup!(env,kind,data)
        checked[] += 1
    end
    checked[]
end

include("parallel.jl")

function main(args)
    try
        if length(args) == 3 && first(args) == "--jobs"
            jobs = tryparse(Int,args[2])
            isnothing(jobs) && error("--jobs requires an integer")
            checkparallel(args[3],jobs)
        elseif length(args) <= 1
            isempty(args) ? check(stdin) : open(check,only(args))
        else
            error("usage: check.jl [export.ndjson] | check.jl --jobs N export.ndjson")
        end
        return 0
    catch err
        if !(err isa Verdict)
            Base.showerror(stderr,err,catch_backtrace())
            println(stderr)
            return 3
        end
        println(stderr, err.message)
        return err.code
    end
end

precompile(main,(Vector{String},))

# Compile the normal file entry point and the declaration callback reached
# from JSON's dynamically typed object values into the Julia package cache.
precompile(check,(IOStream,))
precompile(checkdecl!,(ExportEnv,String,JSON.Object{String,Any}))
precompile(matchprimitive!,(ExportEnv,String,JSON.Object{String,Any}))

# Projection operands are semantic values. Dynamic calls during full exports
# reach these combinations even when the small installation workload does not.
for source in (VVar, VProj, VApp, Delayed), ty in (VConst, VApp, Delayed)
    precompile(projectiontype, (ExportEnv, Int32, Int32, source, ty))
end
precompile(reduciblewhnf, (ExportEnv, VString))
precompile(checkterm, (ExportEnv, Int32, Scope, VProj))
precompile(nativeop, (ExportEnv, Symbol, Delayed, Delayed))

# Primitive fingerprints serialize nested tuples for levels and expression fields.
for fields in (NTuple{3,String},Tuple{NTuple{3,String},String})
    precompile(digest,(Tuple{String,fields},))
end
precompile(digest,(NTuple{3,String},))
precompile(branchcall,(ExportEnv,VApp,Int,VSmallNat,CaseBranch,BranchCall))
for expected in (VBinder,VApp)
    precompile(checkdeepbody,(ExportEnv,Int32,Scope,expected))
end

# Exercise dynamic dispatch on parsed declarations during package installation.
const precompile_export = joinpath(@__DIR__,"precompile.ndjson")
Base.include_dependency(precompile_export)
@compile_workload begin
    open(check,precompile_export)
end

end
