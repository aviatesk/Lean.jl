# Regenerate src/primitive_signatures.toml from exports of the arithmetic operations
# for every supported Lean release (see README). Write to a temporary file first.
import Lean
import TOML
const K = Lean
const NAT_OPS = ("div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight")
const INT_OPS = ("add", "sub", "mul", "neg")
const OPS = Set(K.NamePart[type, op] for (type, operations) in (("Nat", NAT_OPS), ("Int", INT_OPS))
    for op in operations)

# Record the group path of each declaration and the digest of each primitive operation.
function fingerprintgroup!(groups, operations, e, kind, data)
    K.checkdecl!(e, kind, data)
    ids = K.groupnames(e, kind, data)
    path = K.qualified(e, first(ids))
    h = K.fingerprint(e, kind, data, ids)
    for id in ids
        e.fingerprints[id] = h
    end
    push!(groups, collect(path))
    path in OPS && h ∉ get!(Vector{String}, operations, path) && push!(operations[path], h)
end

function fingerprintexport!(groups, operations, path)
    open(path) do io
        K.readexport((e, kind, data) -> fingerprintgroup!(groups, operations, e, kind, data), io)
    end
end

# Every release must define each operation the same way or contribute its own digest;
# an operation that no export defines cannot be enabled.
function signaturetable(paths)
    groups = Set{Vector{K.NamePart}}()
    operations = Dict{K.NamePath,Vector{String}}()
    foreach(path -> fingerprintexport!(groups, operations, path), paths)
    keys(operations) == OPS || error("incomplete primitive exports")
    rows = [
        Dict("name" => collect(op), "digest" => digest)
        for op in sort!(collect(keys(operations)); by = K.fingerprintkey) for digest in operations[op]
    ]
    Dict("groups" => sort!(collect(groups); by = K.fingerprintkey), "operations" => rows)
end

isempty(ARGS) && error("usage: primitive_signatures.jl Init.ndjson...")
TOML.print(stdout, signaturetable(ARGS); sorted = true)
