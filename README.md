# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation with lazy arguments.

It has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports. In one
single-core run, it checked Mathlib's 721,845 declaration groups in 3 minutes
and 56 seconds, including Julia startup and JIT compilation.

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

The instruction comparison used one fresh process per checker on the same
ARM64 core, with Julia 1.13.4 and nano-lean 0.4.4.

| Export | Lean.jl instructions (billions) | nano-lean instructions (billions) |
| --- | ---: | ---: |
| Init | 192.3 | 25.5 |
| Std | 241.7 | 39.1 |
| Mathlib | 2011.8 | 414.2 |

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

On Linux, compare retired user-space instructions for the same export on one
core. Each run includes process startup, JIT compilation, and verification.
The instruction comparison defaults to a target ratio of 1.0 against nano-lean.

```sh
python3 bench/compare.py Mathlib.ndjson --metric instructions --cpu 0 --nano /path/to/nl-fast
```

On systems with multiple PMUs, use `--event` to select the instructions event
for the pinned core. Arena ranks correctness first and expresses Mathlib
instruction counts as virtual time at 6 billion instructions per second.
[Lean Kernel Arena scoring](https://arena.lean-lang.org/#details)
