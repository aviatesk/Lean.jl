# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation.

Lean.jl has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports.
See [Lean Kernel Arena PR #430](https://github.com/leanprover/lean-kernel-arena/pull/430)
for the Arena submission.

## Quick start

Lean.jl requires Julia 1.12.6 or later.

On ARM64 or x86-64 Linux, enter the Nix development shell from the repository
root. It provides Julia 1.14.0-beta2, elan, and perf. To produce an input, use
Lean 4.36.0's `leanexport` (NDJSON format 3.1.0).

```sh
nix develop
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
julia --project=. bin/check.jl Init.ndjson
```

Omit the filename to read from standard input. Exit codes `0`, `1`, `2`,
and `3` indicate acceptance, rejection, an unsupported case or resource
limit, and an internal error, respectively.

The same check from a `julia --project=.` session:

```julia-repl
julia> using Lean

julia> Lean.check("Init.ndjson")
```

`Lean.check` returns the number of declaration groups checked and throws
`Lean.Verdict` for rejected or unsupported exports. It also accepts an open
`IO` stream, which remains open after the call. Use `?Lean.check` for details.
The first import builds a package image with native code for common checking paths.
Julia compiles any remaining specializations as needed.

## Single-thread benchmarks

Both checkers verified the same complete Mathlib export in fresh processes
pinned to one ARM64 core. Lean.jl (`a1d516be5e`) used Julia 1.14.0-beta2 with
`-O3 --min-optlevel=3 --inline=yes` and a prebuilt package image.
nano-lean 0.4.6 was built with profile-guided optimization and ran with its
cache disabled.

| Checker | Retired user-space instructions |
| --- | ---: |
| Lean.jl | 318,400,068,823 |
| nano-lean | 338,268,775,691 |

Lean.jl retired 5.9% fewer instructions than nano-lean in this run.

## JuliaLean verification

Lean.jl `f31df18158` checked the complete 4.95 GB JuliaLean `julia-base` export
(Lean 4.34.1) in 47 min 59 s on one thread. Revision `a1d516be5e` passed seven
reduced JuliaLean exports; it has not been tested on the full JuliaLean export.
