# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation with lazy arguments.

It has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports. In one
single-core run, it checked Mathlib's 739,167 declaration groups in 15 minutes
and 21 seconds.

## Quick start

Use Julia and the Lean 4.36.0 toolchain with `leanexport` (NDJSON format 3.1.0).
On Linux, `nix develop` provides Julia, elan, Python, and perf.

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
julia --project=. bin/check.jl Init.ndjson
```

Run the checker without a filename to read from standard input. Exit codes
`0`, `1`, `2`, and `3` indicate acceptance, rejection, an unsupported case
or resource limit, and an internal error, respectively.

## Development

```sh
julia --project=. -e 'using Pkg; Pkg.test()'
julia --project=. bench/profile.jl declarations Std.ndjson
```

Parallel verification is available for development. Each worker checks
declaration types and transparent definitions, and the workers divide the
theorem and opaque bodies among themselves.

```sh
julia --threads=4 --project=. bin/check.jl --jobs 4 Mathlib.ndjson
```

Use the regular single-threaded command for performance measurements.

The [Lean Kernel Arena](https://arena.lean-lang.org/) provides reference
workloads for checker development.
