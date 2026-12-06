module Lean

import TOML
using SHA: sha256

export check, Verdict

"""
    Verdict <: Exception

A kernel verdict thrown by [`check`](@ref). Code `1` means the export was
rejected and code `2` means a feature was unsupported or a resource limit
was reached. The `message` field describes the cause.
"""
struct Verdict <: Exception
    code::Int
    message::String
end

Base.showerror(io::IO, err::Verdict) = print(io, err.message)
reject(message) = throw(Verdict(1, message))
decline(message) = throw(Verdict(2, message))

include("cycleinline.jl")
include("levels.jl")
include("values.jl")
include("tables.jl")
include("names.jl")
include("environment.jl")
include("json_reader.jl")
include("ndjson.jl")
include("fastrecords.jl")
include("inlined.jl")
include("evaluate.jl")
include("reduce.jl")
include("infer.jl")
include("convert.jl")
include("declarations.jl")
include("inductive.jl")
include("nested.jl")
include("quotient.jl")
include("numerals.jl")
include("primitive_signatures.jl")
include("check.jl")
include("parallel.jl")
include("workload.jl")

end # module Lean
