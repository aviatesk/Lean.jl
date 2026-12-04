# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation with lazy arguments.

It has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports. In one
single-core run, it checked Mathlib's 739,167 declaration groups in 9 minutes
and 2 seconds, including Julia startup and JIT compilation. [Benchmark revision](https://github.com/tani/Lean.jl/commit/99aa8e5).

## Quick start

Use Julia and the Lean 4.36.0 toolchain with `leanexport` (NDJSON format 3.1.0).
On Linux, `nix develop` provides Julia, elan, Python, and perf.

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
Lean loads from source and compiles methods as needed in the current session.

```sh
julia --project=. bin/check.jl Init.ndjson
```

Run the checker without a filename to read from standard input. Exit codes
`0`, `1`, `2`, and `3` indicate acceptance, rejection, an unsupported case
or resource limit, and an internal error, respectively.

## Single-thread benchmarks

At the benchmark revision, both checkers verified the same Lean 4.36.0 NDJSON files on one ARM64 core.
Times are medians of three fresh processes and include startup, NDJSON parsing,
and kernel verification. Lean.jl used a populated package cache, and its times
include JIT compilation.
The official kernel ran via [`leanchecker --from-export`](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean).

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
    y-axis "Elapsed time (s)" 0 --> 70
    bar [39.95, 8.05, 61.94, 15.04]
```

| Export | Lean kernel CPU time | Lean.jl CPU time |
| --- | ---: | ---: |
| Init | 39.87 s | 8.03 s |
| Std | 61.89 s | 15.04 s |

## Development

```sh
julia --project=. -e 'using Pkg; Pkg.test()'
julia --project=. bench/profile.jl declarations Std.ndjson
```

Parallel verification is available for development. Each worker checks
declaration types and transparent definitions, and the workers divide the
theorem and opaque bodies among themselves.

In a Julia session started with `--threads=4`, use
`Lean.check("Mathlib.ndjson"; jobs=4)`.

```sh
julia --threads=4 --project=. bin/check.jl --jobs 4 Mathlib.ndjson
```

Use the regular single-threaded command for performance measurements.

The [Lean Kernel Arena](https://arena.lean-lang.org/) provides reference
workloads for checker development.
