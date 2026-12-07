# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation.

It has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports, and it
returns the expected verdict for every test of the current
[Lean Kernel Arena](https://arena.lean-lang.org/) round. In one single-core
run, it checked Mathlib's 721,845 declaration groups in 3 minutes and 56
seconds, including Julia startup and JIT compilation.

## Quick start

Use Julia 1.11 or newer and the Lean 4.36.0 toolchain with `leanexport`
(NDJSON format 3.1.0). On Linux, `nix develop` provides Julia 1.14, elan, and
perf.

```sh
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
julia --project=.
```

```julia-repl
julia> using Lean

julia> Lean.check("Init.ndjson")
```

`Lean.check` returns the number of declaration groups checked and throws
`Lean.Verdict` for rejected or unsupported exports. It also accepts an open
`IO` stream, which remains open after the call. Use `?Lean.check` for details.
The first import builds a package image with native code for common checking paths.
Julia compiles any remaining specializations as needed.

```sh
julia --project=. bin/check.jl Init.ndjson
```

Run the checker without a filename to read from standard input. Exit codes
`0`, `1`, `2`, and `3` indicate acceptance, rejection, an unsupported case
or resource limit, and an internal error, respectively.

## Single-thread benchmarks

Both checkers verified the same Lean 4.36.0 NDJSON exports. Init and Std
times are medians of three fresh processes pinned to the same 3.9 GHz ARM64
core, recorded before the Mathlib instruction tuning. Times include startup,
parsing, and verification. Lean.jl used Julia
1.13.4 and includes first-run JIT compilation. The official kernel ran via
[`leanchecker --from-export`](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean).

```mermaid
---
config:
  xyChart:
    height: 320
    showDataLabel: true
    showDataLabelOutsideBar: true
---
xychart-beta horizontal
    x-axis ["Init / Lean kernel", "Init / Lean.jl", "Std / Lean kernel", "Std / Lean.jl"]
    y-axis "Elapsed time (s)" 0 --> 75
    bar [45.27, 24.50, 68.76, 29.85]
```

| Export | Lean kernel CPU time | Lean.jl CPU time |
| --- | ---: | ---: |
| Init | 45.26 s | 24.43 s |
| Std | 68.71 s | 29.82 s |

Mathlib used one fresh process per checker, pinned to separate ARM64 cores of
the same model and maximum frequency.

| Checker | Mathlib elapsed time | Mathlib CPU time |
| --- | ---: | ---: |
| Official Lean kernel | 27:23.78 | 1641.53 s |
| Lean.jl | 3:55.54 | 235.42 s |

Earlier measurements with a populated Julia package cache are available in
[the previous benchmark revision](https://github.com/tani/Lean.jl/blob/99aa8e5/README.md#single-thread-benchmarks).

The instruction comparison checked the complete Mathlib export in two fresh
processes pinned to the same ARM64 core. Lean.jl used Julia 1.14.0-beta2 with its
package image built before measurement. nano-lean 0.4.6 was built with its
profile-guided `scripts/pgo.sh` and ran with its cache disabled. Both checks
succeeded.

| Checker | Retired user-space instructions |
| --- | ---: |
| Lean.jl | 311,449,706,902 |
| nano-lean | 338,394,434,737 |

## Development

### Tests and style

```sh
julia --startup-file=no tools/check_style.jl
julia --project=. -e 'using Pkg; Pkg.test()'
```

The standalone style checker reports 20–16–120 violations with file and line
numbers. `Pkg.test()` runs the same check.

### Formatting and JETLS

The root project is a Julia workspace. Its `tools` project holds the
development tools, JuliaFormatter and JETLS, and shares the root
`Manifest.toml`. Format the Julia sources (add `--check` to check without
writing files) and report JETLS diagnostics:

```sh
julia --project=tools -e 'using Pkg; Pkg.instantiate()'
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

### Primitive arithmetic signatures

`src/primitive_signatures.toml` lists the digests of the Init definitions
whose closed numerals the checker computes natively. Regenerate it from an
export of the arithmetic operations for every supported Lean release,
currently 4.36.0 and 4.34.1. Lean 4.36.0 ships `leanexport`; for 4.34.1, build
[lean4export](https://github.com/leanprover/lean4export) tag `v4.34.0` with the
`leanprover/lean4:v4.34.1` toolchain and run it with `lake env`.

```sh
ops="Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight"
ops="$ops Int.add Int.sub Int.mul Int.neg"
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
export on one core. Build the package image once before measuring. Each timed
run includes startup, package loading, any remaining JIT compilation, and checking.
By default, the instruction comparison passes only if Lean.jl uses strictly
fewer instructions than nano-lean.

```sh
julia --startup-file=no --threads=1 --project=. -e 'using Lean'
julia --startup-file=no bench/compare.jl Mathlib.ndjson --metric instructions --cpu 0 --nano /path/to/nl-fast
```

On systems with multiple PMUs, use `--event` to select the instructions event
for the pinned core. Arena ranks correctness first and expresses Mathlib
instruction counts as virtual time at 6 billion instructions per second.
[Lean Kernel Arena scoring](https://arena.lean-lang.org/#details)
