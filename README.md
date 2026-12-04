# Julia Lean kernel

The checker reads Lean 4.36 `leanexport` NDJSON format 3.1.0. Its Julia kernel
uses normalization by evaluation with closures and delayed application
arguments. It checks each declaration before making it available to subsequent
declarations. The CLI accepts a filename or standard input. Exit codes are 0
for acceptance, 1 for rejection, 2 for an unsupported case or resource limit,
and 3 for an internal error.

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate(); Pkg.test()'
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
julia --project=. bin/check.jl Init.ndjson
```

The pinned Linux development shell supplies Julia, elan, Python and perf.
Enter it with `nix develop "path:$PWD"`. In the original workspace the Julia executable
also lives at `./.julia-runtime/bin/julia` and its local package depot at
`./.julia-runtime/depot`. Set `JULIA_DEPOT_PATH="$PWD/.julia-runtime/depot:"`
when using that installation.

## Correctness and performance

The checker accepts the full Lean 4.36.0 Init and Std exports. The table
shows median process CPU seconds from three fresh single-threaded runs per
checker, alternating the previous Julia kernel, the revised kernel and
nano-lean on logical CPU 8 of the same AArch64 host. The Julia times include
startup, package loading and JIT compilation with Julia 1.13.4. The nano-lean
revision is `a9f57bb98ef52713ff24a248c50189de0faa8502`.

| Export | Previous Julia | Revised Julia | nano-lean | Revised Julia / nano-lean |
| --- | ---: | ---: | ---: | ---: |
| Init | 7.888 | 7.871 | 4.203 | 1.873 |
| Std | 16.488 | 15.773 | 6.727 | 2.345 |

The Std export contains 557,816,663 bytes and 9,467,771 expressions. Julia
checked all 96,627 declaration groups. In a separate run the second Std check
in the same process took 15.446 CPU seconds. Both exports remain above the
1.2 performance target.

The checker also accepts the full Mathlib export of 6,326,141,213 bytes and
739,167 declaration groups. A fresh Julia 1.13.4 process pinned to logical
CPU 7 used 919.97 CPU seconds and took 921.22 seconds elapsed. The measurement
includes startup, package loading, and any compilation performed in the
process, with the package cache already populated. On the same logical CPU and
input, nano-lean used 93.93 CPU seconds and took 94.00 seconds elapsed. These
single-run measurements put Julia at 9.79 times the reference CPU time.

```sh
elan run leanprover/lean4:v4.36.0 leanexport Std > Std.ndjson
taskset -c 8 python3 bench/compare.py Std.ndjson --nano /path/to/nl-fast
julia --project=. bench/profile.jl declarations Std.ndjson
```

The four most expensive groups in the first Std profile all belonged to
`Std.Tactic.BVDecide.BVExpr.bitblast`. Together they took 3.050 CPU seconds
of the 14.799 measured inside declaration checks. The conversion checker
now keeps the surrounding parameter order during a fuel-limited comparison.
When comparing arguments from left to right it checks the preceding
parameters before applying proof irrelevance at a known proof position.
The division lemma `blastUdiv.denote_blastDivSubtractShift_q` completes in
one pass. Previously it exhausted its first declaration budget and retried.

Definitions, theorems and opaque declarations preceded by at least 32,768
new expression nodes use a temporary 32,768-slot open-evaluation cache. The
ordinary 8,192-slot cache is restored after the declaration, including on a
checking error. This selected the two large `goCache` theorems on Std.

A separate full Std run per revision timed the four declaration groups on
CPU 8. These individual times are single measurements.

| Declaration suffix | CPU seconds before | CPU seconds after | Allocated MB before | Allocated MB after |
| --- | ---: | ---: | ---: | ---: |
| `blastUdiv.denote_blastDivSubtractShift_q` | 1.120 | 0.039 | 158.5 | 5.7 |
| `goCache_Inv_of_Inv._mutual` | 0.891 | 0.888 | 386.6 | 362.7 |
| `blastAdd.go_denote_eq._unary` | 0.667 | 0.699 | 66.6 | 71.4 |
| `goCache_decl_eq._mutual` | 0.300 | 0.370 | 145.2 | 138.2 |

The dependency closure of the four declarations can be exported for shorter runs.

```sh
prefix=Std.Tactic.BVDecide.BVExpr.bitblast
elan run leanprover/lean4:v4.36.0 leanexport Std -- \
  "$prefix.blastUdiv.denote_blastDivSubtractShift_q" "$prefix.goCache_Inv_of_Inv._mutual" \
  "$prefix.blastAdd.go_denote_eq._unary" "$prefix.goCache_decl_eq._mutual" > std-bv-hot.ndjson
```

The application cache uses a one-byte fingerprint and compares both operands
on a fingerprint match. This saves 96 KiB for 32,768 slots. Four alternating
fresh Init runs per version measured 8.883 versus 8.949 CPU seconds on CPU 8
and 8.682 versus 8.778 on CPU 9 with the smaller fingerprint.

The checker compares two suspended applications in their respective scopes,
including bound operands that already hold a neutral application. Constants
and sorts use the universe substitution of their expression. With a probe
depth of eight, the checker proved equality before forcing the applications
in 1,236,374 of 2,093,145 attempts on Init. The previous depth-four probe
proved 1,067,902 of 2,369,811. Later comparisons depend on earlier reductions,
so the number of attempts can change.
In four alternating fresh processes per version on CPU 8, median CPU time
went from 8.436 to 8.287 seconds. In separate warm checks, cumulative
allocations went from 3,808,002,240 to 3,731,617,672 bytes.
With only the depth change, two hardware-counter runs counted 80.35 and
80.51 billion user-mode instructions versus 80.97 and 80.94 billion at
depth four.

For closed expressions, a cache lookup first checks one of 8,192 slots
using both the expression ID and the universe substitution ID. Colliding
keys remain in a dictionary. On full Init, 10,434,932 evaluation-cache hits
came from the primary array and 1,073,323 from the overflow dictionary.
Reset clears the occupied slots. Four alternating fresh runs on CPU 8
measured 8.333 seconds with this cache and 8.471 with a dictionary.
A six-run comparison with counterbalanced order on CPU 8 measured 8.337
for clearing occupied slots, 8.446 for clearing the entire array and
8.333 for the dictionary. On CPU 11, the occupied-slot version measured
16.304 seconds versus 16.809 for the dictionary in four runs per version.
A four-key SIMD probe used AArch64 NEON comparisons. On CPU 11 it measured
16.610 seconds versus 16.679 for a scalar four-key probe. In a separate
CPU 8 comparison it measured 8.629 seconds versus 8.549 for the original
dictionary-only checker. The production probe checks one key at a time.

The open-term caches have 8,192 slots each. In a capacity-only comparison
on CPU 8, four alternating fresh processes per size measured 9.105 CPU
seconds with 8,192 slots and 9.517 with 32,768. In a separate warm run,
cumulative allocations increased from 3.707 GB to 3.906 GB with the smaller
tables. The free-variable mask tracks the low 64 indices independently.
When a binder shifts an untracked variable into range, the importer sets
the high bit conservatively. Comparison with exact variable sets for all
6,137,092 Init expressions found no missing dependencies and tightened
8,945 deep masks. Together the changes measured 8.713 versus 9.233 CPU
seconds in four alternating fresh runs per revision on CPU 9.

In a full Init profile, open Pi evaluation had 371,212 cache hits from
5,139,934 probes. Restricting single-use Pi caching to one captured variable
measured 8.684 versus 8.844 CPU seconds on CPU 8. The slot selector also
uses the next captured variable when it is adjacent and is a local variable
or a delayed value. It hashes mutable values by address and constants by
name. A hit still requires the expression, universe substitution and all
captured values and types to match. Together the two changes measured
8.527 versus 8.638 CPU seconds on CPU 9 in four fresh runs per revision.

The importer stores the free-variable mask and depth, capped use count,
application depth and universe dependence together in a 16-byte record for
each expression. These five fields agreed with the previous implementation
on all 6,137,092 Init expressions. Four alternating fresh CLI runs per
revision on CPU 9 measured medians of 8.802 CPU seconds before the change
and 8.635 seconds after it.

Nested lexical scopes share their universe substitution, including the ID
used for cache lookups.
In the second full Init check per implementation in a common Julia process,
cumulative allocations fell from 4,497,439,752 to 4,253,271,136 bytes.
Four alternating fresh CLI runs per revision on CPU 8 measured medians
of 9.550 seconds before this change and 9.391 seconds after it.
The lexical scope is now an immutable pair of a binding and a universe
substitution. A binding keeps local cache entries for one substitution and
discards them when that substitution changes. In a separate full Init
comparison the second check allocated 3,702,571,280 bytes, down from
4,257,166,120. Four alternating fresh CLI runs per revision on CPU 8
measured medians of 9.847 seconds before and 9.332 seconds after.
Bound-variable lookup checks the lexical depth once and follows concrete
parent links. Four alternating fresh Init runs per revision on CPU 9 measured
medians of 9.237 CPU seconds before the change and 9.084 seconds after it.
Separate hardware counter runs on CPU 10 counted 86.90 billion user-mode
instructions before the change and 85.77 billion after it.
Before changing the file input buffer, separate `perf stat` runs counted 89.1 billion user-mode instructions for
Julia on logical CPU 10 and 25.5 billion for nano-lean on logical CPU 8.
For file input, the importer reads each block into a buffer whose storage
can be transferred directly to a Julia string. On CPU 10, the full Init import
allocated 769,553,512 bytes versus 1,117,328,008 previously. Four alternating
fresh CLI runs per revision on CPU 8 measured a median of 9.956 CPU seconds
before this change and 9.579 seconds after it.
The Init importer recognizes the compact numeric and string name records from
leanexport. For compact constant records it decodes universe arguments into a
reusable buffer and copies the sequence when interning a new list. On CPU 9,
four alternating warm imports per revision measured median CPU times of
0.828 seconds before this change and 0.792 seconds after it. Allocations fell
from 769.6 MB to 740.6 MB. All node fields, metadata and 1,904 interned
universe lists agreed on the full Init file. Escaped names and long numeric components use the general decoder.
It computes each node's binder dependencies, universe dependence and application
depth together, dispatching on the kind of expression. The metadata and the
node fields agreed on all 6,137,092 Init expressions before and after this
change. Four alternating warm imports per revision on CPU 9 gave medians of
0.889 seconds before the change and 0.857 seconds after it.
For a regular file the importer reserves capacity for expression nodes and
their metadata using the remaining byte count. The initial estimate is capped
at 8,388,608 nodes and the arrays grow when needed. On CPU 9, four alternating
fresh CLI runs per revision measured 10.297 seconds before reserving capacity
and 10.043 seconds after. Median peak RSS fell from 975 MiB to 927 MiB.
The overflow dictionaries for closed expressions store a concrete entry
containing the semantic value. This gives Julia a single dictionary insertion
method for every kind of cached value. When this representation was introduced, a comparison on CPU 9 measured
10.381 seconds before the change and 9.865 seconds after it.
Recursor reduction builds the parameter and projection fields of a neutral
structure in a single vector. Application of a sequence of arguments uses a
loop shared across semantic head types. Four fresh CLI runs per revision on
CPU 9 measured a median of 10.173 seconds before these changes and 9.857
seconds after them.
Projection comparison and direct recursor reduction now read the required
fields from the application spine. Four alternating fresh Init runs per
revision on CPU 9 measured 9.662 CPU seconds before this change and 9.576 after.
For an application whose operand is a bound variable, its node stores the
lexical index alongside the operand expression ID. Inference uses one lookup
for the argument value and its type, then compares that type with the function
domain. An alternating comparison of four fresh CLI processes per revision
on CPU 8 measured 14.907 seconds before this change and 14.088 seconds after.
Weak-head reduction retains the application head in a local variable while
selecting the reduction rule. Spine traversal accesses each argument through
its application node. This lets Julia infer field types on these hot paths.
On CPU 9, four alternating fresh CLI runs per revision gave median CPU times
of 14.579 seconds before these changes and 13.097 seconds after them.
System profiling then identified runtime method lookup during structural
comparison, equivalence-cache lookup and bidirectional checking. Compiling
a common implementation for all semantic value types at these three entry
points reduced fresh-process CPU time from 12.926 to 12.059 seconds in a
separate four-run alternating comparison on CPU 9. The equivalence cache
stores one parent per hash slot and verifies the identity of the key on each
lookup. Collisions evict previous entries and trigger ordinary conversion
when the missing equality is needed. Four alternating CLI runs per revision on
CPU 8 measured 12.221 seconds with the identity dictionary and 11.803 seconds
with the direct-mapped cache. A subsequent profile found more runtime method
lookup when unfolding definitions and replaying application spines. Sharing
the implementation across semantic value types on those paths and reading
memoized results once reduced fresh CLI CPU time from 12.551 to 11.641
seconds in four alternating runs per revision on CPU 9. For neutral
applications, the cache first compares a 32-bit hash tag. A matching tag
requires checking both the function and the argument for identity before
returning the cached application. This reduced CPU time from 11.774 to
11.200 seconds in four alternating fresh CLI runs per revision on CPU 8.
When applying a neutral application to a delayed operand, the checker hashes
the addresses of these two mutable values directly. The existing identity
checks still decide every hit. Four alternating fresh CLI processes per
revision gave medians of 10.554 and 10.096 seconds on CPU 9, and 10.159
and 10.130 seconds on CPU 8, before and after this change.
Primitive selection follows the name components back to the root before
checking the declaration fingerprint. Candidate Nat and List definitions also
use their stored parent and final component to select an operation for
certification. The checks of their types and defining equations still run
before native reduction is enabled. On CPU 10, four alternating fresh CLI
runs per revision gave a median of 18.771 seconds before this change and
18.249 seconds after it.
The checker accepted all 140 public positive fixtures.
It rejected 89 of the 98 negative fixtures and declined nine, with zero false
acceptances. Run the positive and negative Arena fixtures alongside each milestone.
Ordinary declarations reuse bounded NbE caches across declaration boundaries.
Each open-term cache is cleared independently when it reaches its occupancy
limit. An open lambda that fits the capture mask can reuse its value even
if it has only one syntactic reference. An open Pi with one reference uses
the same cache when it captures a single variable. Repeated evaluation of
the enclosing definition can revisit that reference. In four alternating fresh CLI runs per
revision on CPU 8, these changes reduced median CPU time from 14.149 to
13.926 seconds and increased median peak RSS from 868 to 948 MiB.
Open-term caches store the expression and universe substitution in a 64-bit key
and hold the binding and result in parallel arrays. On a warmed full Init check,
this removed about 0.5 GB of cumulative allocations per run. Cache hits still
require agreement on every captured variable and its type. When selecting a
slot, the checker hashes local variables and delayed operands by address.
These accounted for 22.67 million and 13.08 million lookups respectively
in one full Init check. Four alternating fresh CLI runs per revision on
CPU 8 measured 10.412 seconds with the generic identity hash and 10.352
seconds with the specialized hash. The importer marks
expressions that contain universe parameters. Expressions without them share
one cache key across universe substitutions. The universe table stores the ID
of each level's successor alongside it, so constructing the same successor
again needs only an indexed read. A full Init check requested 843,871
successors. In four alternating fresh processes per revision on CPU 8,
median CLI CPU time was 10.495 seconds with dictionary lookup and 10.071
seconds with indexed lookup. Bidirectional checking and type
inference share the checked types of open lambdas under matching bindings.
A separate comparison on CPU 8 alternated four fresh CLI runs of each
revision on the full Init export. Median CPU time fell from 15.465 to 14.796
seconds after these changes. Optional conversion
probes also remember unsuccessful value pairs in a bounded table for one
declaration attempt. A hit must match both identities, the binder depth and
the proof-irrelevance mode. Required conversion always runs independently of
these misses.
The checker clears these caches before a retry and on both sides of a group
that installs inductive or quotient reduction rules. A retry doubles the
initial budget for conversion limits or quadruples it for beta reduction,
up to 80 million reductions per attempt. On a retry,
conversion can detect different constructors in the fields of fully applied
data constructors before evaluating their other fields. This shortcut requires
the inductive family to inhabit Type at every universe substitution.
When a weak-head normal form is required, the checker can reduce the scrutinee
of a checked matcher directly, including a projected structure field. A branch
that calls another checked matcher evaluates its operands in their original
lexical scopes and universe substitutions.
For checked natural-number additions with small literal offsets, conversion
can compare the offsets when the two expressions share a base.
Conversion checks deep constructor chains by comparing the prefix arguments
and continuing iteratively on the final field. It also compares repeated applications of one neutral local function
iteratively. This checks the public Church numerals fixture without exhausting
the conversion stack.
The tutorial suite and `init-prelude` are smaller regression inputs for
individual changes. The public archive excludes the largest exports.
[Arena test inputs](https://arena.lean-lang.org/)

```sh
julia --project=. bench/arena.jl .bench/tests tutorial
julia --project=. bench/profile.jl check .bench/tests/good/init-prelude.ndjson
julia --project=. bench/profile.jl import Init.ndjson
taskset -c 8 julia --startup-file=no --threads=1 --project=. bench/startup.jl Init.ndjson
julia --project=. bench/profile.jl declarations Init.ndjson
julia --project=. bench/profile.jl allocations Init.ndjson
julia --project=. bench/profile.jl allocations Init.ndjson JuliaProject.VApp
taskset -c 9 python3 bench/compare.py Init.ndjson --nano /path/to/nl-fast
perf stat -e task-clock,instructions:u julia --project=. bin/check.jl Init.ndjson
```

Julia builds its package cache by checking a 71,940-byte Lean 4.36.0 export.
This compiles methods reached through dynamic dispatch in the importer and
kernel. The package also precompiles semantic operand combinations used in
projection inference, natural arithmetic and string normalization. On the
same Init input the sum of compilation trace timings fell from 1.797 seconds
(199 records) to 1.385 seconds (187 records) after adding these combinations. The CLI checks the full
input in every measured process. Adding a small tree nested under List to the
installation workload exercised nested inductive checking. In two full Init
traces on CPU 11, this reduced the runtime compilation records from 125 to 97
and their summed timings from 1.490 to 1.059 seconds. Four alternating fresh
CLI runs per revision on CPU 9 measured median CPU times of 9.266 seconds
before the workload change and 9.212 seconds after it. To regenerate the package workload, run

```sh
mkdir -p .bench/precompile
(cd bench && elan run leanprover/lean4:v4.36.0 lean -o ../.bench/precompile/Workload.olean Workload.lean)
LEAN_PATH=.bench/precompile elan run leanprover/lean4:v4.36.0 leanexport Workload -- Nat.add_zero Prod.fst Quot.sound List.map_cons Workload.Tree > src/precompile.ndjson
```

Numeric conversion and primitive evaluation share compiled code across their
semantic operand types. Argument collection and local cache insertion do so
as well. Two full Init compilation traces on CPU 9 contained 154 records
before the change and 125 after it. The summed trace timings fell from 1.110
to 0.926 seconds. Four fresh CLI runs per revision on that core measured a
median of 9.701 CPU seconds before the change and 9.630 seconds after it.

The routines that recover a semantic value's type or sort and compare
inductive signatures share machine code across operand types. On CPU 8,
four alternating fresh Init runs per revision measured 8.7556 seconds
before the change and 8.6474 after it. The local scope's overflow dictionary
and the type table for deep applications now store the same concrete entry
as the closed-term cache. A separate CPU 8 comparison of this storage change
measured 8.607 versus 8.561 seconds. In full Init traces on CPU 11, runtime
compilation records fell from 71 to 64, removing seven specializations of
dictionary insertion for individual semantic value types.

The package cache includes the CLI entry point, common tuple shapes in
primitive fingerprint serialization, and semantic arguments observed in
branch evaluation and deferred body checking. Two full Init compilation
traces on CPU 11 had 95 records before and 85 after this change. The sum
of their reported timings fell from 1.061 to 0.678 seconds. In a separate
comparison on CPU 8, four alternating fresh runs per revision measured
median CPU times of 8.947 seconds before and 8.795 after the change.

The fresh-process comparison includes Julia startup, package loading and
runtime compilation. The package is precompiled before benchmarking. To
measure these costs separately, `bench/startup.jl` loads the package once
and checks the complete file twice, each time in a new kernel environment.
In a fresh single-threaded process on CPU 9, CPU time was
0.101 seconds up to script entry, 0.096 seconds for package loading,
7.746 seconds for the first check and 7.409 seconds for the second check.
Julia's compilation timer reported 0.299 seconds of elapsed time inside
the first check and zero inside the second. These are separate measurements
from the fresh CLI comparison. Each check includes reading and importing
the NDJSON from the warmed filesystem cache.

The profile script warms the selected workload before sampling it. Its
`declarations` mode reports the 30 declaration groups with the highest process
CPU time, together with the bytes allocated while checking each group.
`allocations` samples heap allocations and reports their types and kernel
source lines. Passing a type from this report groups its samples by the first
ten kernel stack frames. The CPU comparison launches fresh single-threaded processes, alternates their order,
and measures user plus system CPU time. Both implementations must accept the
same input before a ratio is reported. The default target is at most 1.2 times
nano-lean's median CPU time and can be set with `--max-ratio`. Use identical
CPU affinity for both programs. The `taskset` example pins both child processes
to logical CPU 9. Choose an available CPU on your machine.
[Benchmark reference revision](https://github.com/sdiehl/nano-lean/tree/a9f57bb98ef52713ff24a248c50189de0faa8502)

## Reduction of list operations

After checking the definition of `List.map`, `List.foldr`, `List.get!Internal`, or `List.zipWithAll`,
the kernel checks its constructor equations with fresh symbolic arguments.
It checks the types of the list constructors and the operation, then compares
each proposed right-hand side with the unfolded definition using definitional
equality. Evaluation uses a shortcut only for constructor cases that passed
these checks. On Lean 4.36 Init, three of the four `zipWithAll` equations pass.
A nonempty first list paired with an empty second list uses ordinary unfolding.
For `List.get!Internal`, the checker verifies indexing a cons at zero and at
a successor. It traverses exposed cells for concrete indices up to 4096. If
the remaining list is empty or neutral, the original function handles the
remaining index using the supplied instance.

## Closed arithmetic

When two natural-number additions share a base, conversion can compare the
concrete successor counts established by the checked defining equations of
addition. This keeps a large shared definition folded while comparing offsets.
For a certified `Nat.ble` or `Nat.beq` comparison between a literal and an
open sum, the checker can cancel a positive literal addend bounded by the
opposite literal. For example, `Nat.ble 4294967296 (x + 2048)` reduces to
`Nat.ble 4294965248 x`. This follows from the checked successor equations of
both operations and preserves the comparison on the open remainder.
Lean also exports additions that have already unfolded to a projection of a
partially applied recursor. The checker unfolds the certified addition on two
fresh Nat variables and matches the projection, motive, and minor premises
against the export before using the recursor's literal argument as an offset.
On an isolated export of `Char.ofOrdinal_le_of_le._proof_1_6`, the warm
declaration check went from 0.253 to 0.010 CPU seconds and allocated 3.0 MB
instead of 56.1 MB on logical CPU 11.

For well-founded arithmetic definitions the checker fingerprints the checked
declarations and their transitive dependencies before enabling native
evaluation, using machine words for small natural numbers and promoting to BigInt
on overflow. Signed addition, subtraction, multiplication and negation return
the corresponding `Int.ofNat` or `Int.negSucc` constructor. The reference
table comes from Lean 4.36.0. An altered dependency
disables the corresponding shortcut. To reproduce the table, use the pinned
exporter and compare the parsed JSON objects.

```sh
elan run leanprover/lean4:v4.36.0 leanexport Init -- Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Int.add Int.sub Int.mul Int.neg > arithmetic.ndjson
julia --project=. bench/primitive_signatures.jl arithmetic.ndjson > regenerated.json
julia --project=. -e 'using JSON; @assert JSON.parsefile("regenerated.json") == JSON.parsefile("src/primitive_signatures.json")'
```

## SIMD and NDJSON import

The NDJSON scanner uses libc's CPU-dispatched `memchr`. The benchmark compares
it with a scalar byte loop and, on little-endian AArch64, a 16-byte NEON
implementation that packs matching lanes into a bit mask. It
alternates the implementations, warms both, and reports process CPU seconds for
record scanning and expression import separately.

```sh
taskset -c 9 julia --project=. --threads=1 bench/simd.jl Init.ndjson 5
```

On the local Lean 4.36.0 Init export (347,772,063 bytes, SHA-256
`93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`),
the five-run CPU medians were as follows.

| Workload | Scalar | CPU-dispatched memchr | 16-byte NEON |
| --- | ---: | ---: | ---: |
| Scan 6,495,296 records | 0.247 s | 0.168 s | 0.160 s |
| Import 6,137,092 expression nodes | 1.088 s | 1.018 s | 1.022 s |

Both measurements include reading the file from the warmed filesystem cache.
The CLI retains `memchr`, which had the lowest median for expression import.
Full verification also runs type inference and definitional equality.

A separate experiment compared each fixed JSON field delimiter using an LLVM
byte vector of exactly the delimiter length. Four alternating full Init imports
per implementation on CPU 8 gave medians of 0.937 CPU seconds for the scalar
delimiter matcher and 0.944 seconds for the vector matcher. The CLI uses the
scalar matcher for these delimiters.

A four-byte decimal index decoder was also benchmarked on CPU 8. It used
packed integer operations to validate and combine four ASCII digits, with
a scalar tail. After a full warm-up, six alternating full Init imports gave
median process CPU times of 0.897 seconds for the scalar decoder and 0.880
seconds for the packed decoder. The two agreed on 102,070 boundary, malformed
and randomized inputs. A later full Init verification comparison used four
fresh CLI processes per revision on CPU 11. The scalar decoder measured
18.810 CPU seconds and the packed decoder 19.042 seconds. The production
decoder retains its scalar loop.

A separate AArch64 experiment replayed the operands of 27,837 closed integer
list additions, subtractions and linear combinations reached during full Init
verification (136,737 result elements). Four alternating runs of 100 replays
gave median process CPU times of 0.02857 seconds for a Julia loop and
0.03028 seconds for explicit two-lane widening multiply-adds. These timings
cover arithmetic on materialized arrays. The production checker continues to
evaluate these list operations through their checked Lean definitions.
