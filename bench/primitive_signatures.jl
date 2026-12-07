# Regenerate src/primitive_signatures.toml from exports of the arithmetic operations and
# `ite` for every supported Lean release (see README). Write to a temporary file first.
using Lean: Lean
using TOML: TOML
const K = Lean
const NAT_OPS = ("div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight")
const INT_OPS = ("add", "sub", "mul", "neg")
const OPS =
    Set(K.NamePart[type, op] for (type, operations) in (("Nat", NAT_OPS), ("Int", INT_OPS)) for op in operations)
push!(OPS, K.NamePart["ite"])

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
    if path in OPS && h ∉ get!(Vector{String}, operations, path)
        push!(operations[path], h)
    end
end

function fingerprintexport!(groups, operations, path)
    open(path) do io
        return K.readexport((e, kind, data) -> fingerprintgroup!(groups, operations, e, kind, data), io)
    end
end

# Every release must define each operation the same way or contribute its own digest;
# an operation that no export defines cannot be enabled.
function signaturetable(paths)
    groups = Set{Vector{K.NamePart}}()
    operations = Dict{K.NamePath, Vector{String}}()
    foreach(path -> fingerprintexport!(groups, operations, path), paths)
    if !(keys(operations) == OPS)
        error("incomplete primitive exports")
    end
    rows = [
        Dict("name" => collect(op), "digest" => digest) for
        op in sort!(collect(keys(operations)); by = K.fingerprintkey) for digest in operations[op]
    ]
    return Dict("groups" => sort!(collect(groups); by = K.fingerprintkey), "operations" => rows)
end

if isempty(ARGS)
    error("usage: primitive_signatures.jl Init.ndjson...")
end
TOML.print(stdout, signaturetable(ARGS); sorted = true)
