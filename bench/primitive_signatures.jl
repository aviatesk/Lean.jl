# Use an official, pinned leanexport binary to generate the input described
# in README. Send the output to a temporary file before replacing the table.
using JuliaProject, JSON
const K = JuliaProject
const NAT_OPS = ("div","mod","gcd","land","lor","xor","shiftLeft","shiftRight")
const INT_OPS = ("add","sub","mul","neg")
const OPS = Set(JSON.json([type,op]) for (type,operations) in (("Nat",NAT_OPS),("Int",INT_OPS)) for op in operations)
groups = String[]
operations = Dict{String,String}()
open(only(ARGS)) do io
    K.readexport(io) do e,kind,data
        K.checkdecl!(e,kind,data)
        ids = K.groupnames(e,kind,data)
        path = K.qualified(e,first(ids))
        h = K.fingerprint(e,kind,data,ids)
        for id in ids
            e.fingerprints[id] = h
        end
        push!(groups,path)
        path in OPS && (operations[path] = h)
    end
end
length(operations) == length(OPS) || error("incomplete primitive export")
println(JSON.json((;groups=sort!(groups),operations)))
