# Use an official, pinned leanexport binary to generate the input described
# in README. Send the output to a temporary file before replacing the table.
import Lean
import TOML
const K = Lean
const NAT_OPS = ("div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight")
const INT_OPS = ("add", "sub", "mul", "neg")
const OPS = Set(K.NamePart[type, op] for (type, operations) in (("Nat", NAT_OPS), ("Int", INT_OPS))
    for op in operations)
groups = Vector{K.NamePart}[]
operations = Dict{K.NamePath,String}()
open(only(ARGS)) do io
    K.readexport(io) do e, kind, data
        K.checkdecl!(e, kind, data)
        ids = K.groupnames(e, kind, data)
        path = K.qualified(e, first(ids))
        h = K.fingerprint(e, kind, data, ids)
        for id in ids
            e.fingerprints[id] = h
        end
        push!(groups, collect(path))
        path in OPS && (operations[path] = h)
    end
end
length(operations) == length(OPS) || error("incomplete primitive export")
rows = [
    Dict("name" => collect(path), "digest" => operations[path])
    for path in sort!(collect(keys(operations)); by = K.fingerprintkey)
]
TOML.print(stdout, Dict("groups" => sort!(groups; by = K.fingerprintkey),
        "operations" => rows); sorted = true)
