# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation.

Lean.jl has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports
and matched every expected verdict in the [Lean Kernel Arena](https://arena.lean-lang.org/)
test archive. See below for single-thread timings and instruction counts.
Benchmarked revisions are listed alongside the results.

## Quick start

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

Lean.jl commit `3e7b5fb` and the official Lean kernel (tag `v4.36.0`)
verified the same Lean 4.36.0 NDJSON exports. Each run used a fresh process
pinned to the same ARM64 core. Lean.jl used Julia 1.14.0-beta2 with a
prebuilt package image. Times include startup, parsing, and verification;
CPU time is user plus system time. Init and Std report medians of three
runs; Mathlib was run once. Std elapsed time varied substantially across runs.

| Export | Lean kernel elapsed | Lean.jl elapsed | Lean kernel CPU | Lean.jl CPU |
| --- | ---: | ---: | ---: | ---: |
| Init | 34.70 s | 4.90 s | 34.67 s | 4.89 s |
| Std | 109.96 s | 22.43 s | 73.52 s | 14.55 s |
| Mathlib | 1867.54 s | 272.21 s | 1767.60 s | 191.59 s |

The instruction comparison checked the complete Mathlib export in two fresh
processes pinned to the same ARM64 core. Lean.jl used Julia 1.14.0-beta2 with its
package image built before measurement. nano-lean 0.4.6 was built with its
profile-guided `scripts/pgo.sh` and ran with its cache disabled. Both checks
succeeded.
Lean.jl revision measured: `6cfa23f3a0`. The exact nano-lean commit was not recorded.

| Checker | Retired user-space instructions |
| --- | ---: |
| Lean.jl | 321,520,049,174 |
| nano-lean | 338,259,695,117 |

Lean.jl retired 4.9% fewer instructions than nano-lean in this run.

## JuliaLean verification

Both runs checked the complete 4.95 GB JuliaLean `julia-base` export
(Lean 4.34.1) with Julia 1.14.0-beta2 and exited with code 0:

| Lean.jl revision | Workers | Elapsed |
| --- | ---: | ---: |
| `f31df18158` | 1 | 47 min 59 s |
| `b1abffa092` | 3 | 29 min 3 s |

The newer Mathlib revision above passed seven reduced JuliaLean exports but
has not been checked against the full JuliaLean export.

```sh
julia -O3 --min-optlevel=3 --inline=yes --startup-file=no --threads=3 \
    --project=. bin/check.jl --jobs 3 julia-in-lean-julia-base.ndjson
```

## Development

Run these commands from the repository root in `nix develop`. JuliaFormatter
and JETLS are development-only dependencies in `tools/`, pinned by the root
workspace's `Manifest.toml`. Install them with:

```sh
julia --project=tools -e 'using Pkg; Pkg.instantiate()'
```

### Tests and style

```sh
julia --startup-file=no tools/check_style.jl
julia --project=. -e 'using Pkg; Pkg.test()'
```

The standalone style checker reports 20–16–120 violations with file and line
numbers and does not need `--project=tools`. `Pkg.test()` runs the same check.

### Formatting and JETLS

Run JuliaFormatter to normalize the sources, then check the result against
20–16–120. The formatter normalizes line breaks, commas, spacing, and loop
syntax. Standalone `cond && action` and `cond || action` statements are
rewritten to `if`, so a short circuit that ends a body must use `return`;
the formatter rejects such tails before writing. Add `--check` to reject
formatting drift without writing files.
Run JETLS to check for diagnostics at warning severity or higher.

```sh
julia --project=tools tools/format.jl
julia --project=tools tools/jetls.jl
```

### Lean Kernel Arena

Download and unpack the Arena's
[`lean-arena-tests.tar.gz`](https://arena.lean-lang.org/lean-arena-tests.tar.gz),
then check every `good/` export for acceptance and every `bad/` export for
rejection. The script exits with a nonzero status on a wrong verdict.

```sh
julia --project=. bench/arena.jl lean-arena-tests
```

### Primitive signatures

`src/primitive_signatures.toml` lists the digests of the Init definitions
whose closed numerals the checker computes natively, and of the prelude `ite`,
whose lazy branch evaluation is enabled only for the upstream definition.
Regenerate it from an export of these operations for every supported Lean release,
currently 4.36.0 and 4.34.1. Lean 4.36.0 ships `leanexport`; for 4.34.1, build
[lean4export](https://github.com/leanprover/lean4export) tag `v4.34.0` with the
`leanprover/lean4:v4.34.1` toolchain and run it with `lake env`.

```sh
ops="Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight"
ops="$ops Int.add Int.sub Int.mul Int.neg ite"
elan run leanprover/lean4:v4.36.0 leanexport Init -- $ops > Init-4.36.0.ndjson
lake env .lake/build/bin/lean4export Init -- $ops > Init-4.34.1.ndjson  # in the lean4export checkout
julia --project=. bench/primitive_signatures.jl Init-4.36.0.ndjson Init-4.34.1.ndjson > signatures.toml
mv signatures.toml src/primitive_signatures.toml
```

### Profiling

```sh
julia --project=. bench/profile.jl declarations Std.ndjson
```

### Parallel verification

Each worker checks declaration types and transparent definitions, and the
workers divide the theorem and opaque bodies among themselves. In a Julia
session started with `--threads=4`, use `Lean.check("Mathlib.ndjson"; jobs=4)`.

```sh
julia --threads=4 --project=. bin/check.jl --jobs 4 Mathlib.ndjson
```

Use the regular single-threaded command for performance measurements.

### Instruction comparison

On Linux with Julia 1.14, compare retired user-space instructions for the same
export on one core. Lean.jl runs at the highest optimization level with inlining
forced on, and its package image is cached per flag set, so build it once with the
same flags before measuring. Each timed run includes startup, package loading,
any remaining JIT compilation, and checking.
By default, the instruction comparison passes only if Lean.jl uses strictly
fewer instructions than nano-lean.

```sh
julia -O3 --min-optlevel=3 --inline=yes --startup-file=no --threads=1 --project=. -e 'using Lean'
julia --startup-file=no bench/compare.jl Mathlib.ndjson --metric instructions --cpu 0 --nano /path/to/nl-fast
```

On systems with multiple PMUs, use `--event` to select the instructions event
for the pinned core. Arena ranks correctness first and expresses Mathlib
instruction counts as virtual time at 6 billion instructions per second.
[Lean Kernel Arena scoring](https://arena.lean-lang.org/#details)
