# Fused checked-access mechanism study

## Scope and tooling

This is a targeted mechanism study, not a fourth full-scale performance run.
The existing experiment driver prepared byte-equivalent C/Rust outputs for
`fftsp`, `sha3`, `nbody`, and `lists` under Runtime-only, Fused-only, and
Combined+Fused.  `/usr/bin/sample` then collected one 1 ms-interval, at-most
one-second call-stack sample per executable.  `xcrun xctrace` was unavailable.
Artifacts are retained under
`.experiments/p03p-fused-profiling-20261208/`.

The Rust programs were built with the frozen experiment flags (`rustc -O`), so
functions may be inlined.  Runs that finish early yield fewer samples; raw
sample counts therefore cannot be compared as percentages.  The C programs
finished before `sample` attached and produced no usable C stacks.  Their
execution times below come only from the existing P0-3H full-scale run.  No
instrumented Runtime or production source was modified.

## Evidence by program

| program | existing P0-3H result | generated static change | sampled observation | interpretation |
|---|---|---|---|---|
| fftsp | Runtime 51.32x; Fused 12.66x; 75.32% reduction | `offset`: 26→2; `store_at_with`: 0→24; receiver `clone`: 59→6 | Runtime stacks repeatedly contain `store_from`, `load_from`, and `checked_erased_index_from`; fused stacks still contain final access checks | Strongest evidence that removing temporary derived owners on frequent stores accounts for the change; final bounds/owner checks remain |
| sha3 | Runtime 281.32x; Fused 202.29x; Combined+Fused 87.72x | Runtime→Fused: `offset` 112→79, `store_at_with` 0→33, clone 162→90; Combined+Fused also reduces `load` 177→128 and `offset` to 45 | Runtime stacks show pointer drop, `Rc::drop_slow`, `load_from`, and erased-index checks; fused/combined stacks retain final access helpers but fewer temporary-pointer sites | Ablation separates two mechanisms: fusion removes derived-owner work, while Static-first removes `bc` accesses; neither removes all Runtime checks |
| nbody | Runtime 35.70x; Fused 35.72x; Combined+Fused 28.48x | Fused leaves 29 offsets and 66 loads essentially unchanged; Combined reduces stores 16→7 and loads 66→57 | Runtime and Fused samples are structurally similar; Combined+Fused contains `with_mut` and fewer complete structure accesses | Negative control for fusion; the measured improvement is supported by Struct-access, not fused pointer derivation |
| lists | Runtime 36.35x; Fused 36.40x; Combined+Fused 36.60x | no offset or fused-store site; load/store counts largely unchanged | All Rust variants retain `load_from`, `store_from`, aggregate drop, owner clone, and index helpers | Negative control: no eligible fused site and no measured benefit; aggregate clone/drop and checked access remain |

The static source counts above count syntax occurrences, not dynamic calls.
The sampled stacks corroborate that Runtime helpers are executed in these
workloads, but a single short sample is not a precise attribution of total
cycles.  In particular, inclusive call-tree counts double-count nested frames
and exposure durations differ when a fused executable terminates sooner.

## Supported mechanism and remaining cost

The combination of source-level ablation and sampled stacks supports a narrow
causal statement: when generated hot code repeatedly constructs an immediately
consumed derived pointer, fusion removes the temporary owner clone/drop and
offset-object construction while preserving the final owner dispatch,
byte-range/bounds check, and dynamic borrow path.  `fftsp` is the clearest
case; `sha3` additionally demonstrates complementarity with Static-first.
`nbody` and `lists` show that the optimization is not a generic Runtime speedup.

The remaining roughly 9x aggregate slowdown cannot be assigned to one helper.
The samples show residual `load_from`/`store_from`, erased-index checks,
owner/`Rc` operations, aggregate clone/drop, and application code.  The
full-scale measurement also includes external process launch and output-pipe
handling, which dominates some short programs but is not a `Ptr` cost.  C
`-O3` and Rust `-O` are different optimization pipelines.  Without a
long-running in-process workload, hardware counters, or stable symbolized
multi-run profiling, exact percentages for bounds checks, borrowing, owner
dispatch, or reference counting would be unsupported.

## Relation to the full ablation

The mechanism observations agree with the existing six-variant results:
Fused-only supplies most of the aggregate improvement; Static-first is highly
concentrated (`sha3`, `almabench`, `siphash24`); Struct-access explains
`nbody`; and programs without eligible fused sites need not improve.  The
profiling data do not replace or alter the three common-cohort results
(Combined+Fused/C 8.881x--9.020x; 36.7368%--37.5923% reduction from
Runtime-only).

