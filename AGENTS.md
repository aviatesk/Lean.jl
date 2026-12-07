# Performance policy

Lean.jl must use strictly fewer retired user-space CPU instructions than
`nano-lean` to check Mathlib.

Compare successful full checks of the same NDJSON export, including Julia
startup, JIT compilation, import and checking, using
`perf stat -e instructions:u` on the same machine and CPU core. Run both
checkers single-threaded (`--threads=1`, `-j 1`) and disable `nano-lean`'s
cache. Use Julia 1.14. Use smaller inputs during development; only the full
Mathlib comparison establishes whether the target is met.

```sh
julia --startup-file=no bench/compare.jl Mathlib.ndjson --metric instructions --cpu N --nano /path/to/nl-fast
```

Choose one generally applicable implementation based on correctness and
measured performance. Do not use environment variables, command-line flags or
input-specific detection (file names, declaration names, export hashes) to
switch between checking or execution strategies. Environment variables may
control diagnostics.

## Package

`Lean` is one module. `src/Lean.jl` includes every source file; add new files
there. Declare dependencies in `Project.toml` and import them explicitly in
`src/Lean.jl`. Do not add `using` or `import` inside included files.

## Julia: 20–16–120 rule

- **20:** Function and macro definitions may contain at most 20 lines. Do not
  count blank or comment-only lines.
- **16:** Indentation may use at most 16 characters (four levels of four
  spaces). A tab counts as four spaces.
- **120:** A line may contain at most 120 characters, including indentation.
- Use a nonempty docstring to describe the contract of each exported function
  and macro, and a comment above any other function whose contract is not
  evident from its name and signature. Docstring lines count toward the
  20-line limit.

Use named top-level helpers or loops instead of large closures or `do` blocks.
Do not meet the limits by splitting functions unnaturally, compressing
expressions, or shortening identifiers.

# Compilation policy

Loading `Lean` and running `julia --project=. -e 'using Pkg; Pkg.test()'` must
produce zero warnings, including method overwrites, ambiguities and
deprecations, and zero errors. Resolve diagnostics at their source rather than
suppressing them globally (for example with `--warn-overwrite=no` or
`--depwarn=no`).

Check the code with [JETLS](https://github.com/aviatesk/JETLS.jl). Install
its CLI with `julia -e 'using Pkg; Pkg.Apps.add(url="https://github.com/aviatesk/JETLS.jl")'`
(the app lands in `~/.julia/bin`) and run it from the repository root:

```sh
jetls check .
```

It must report zero warnings. Inference warnings such as a possible
`MethodError` on `Nothing` usually mean a guard like
`!isnothing(x) && cond || return` or a re-read field lost its type
narrowing; split the guard or bind the field to a local instead of
suppressing the diagnostic. Such sites also cost runtime dispatch.
