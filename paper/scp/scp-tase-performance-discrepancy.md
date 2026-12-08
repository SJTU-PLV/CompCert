# TASE--SCP performance discrepancy audit

Audit date: 2026-12-05.

This audit is deliberately bounded to the conference manuscript and PDFs,
relevant Git history, `benchmark.py`, `runtime/`, the local recovery record,
the published Zenodo metadata, and the retained SCP experiment archives.  It
does not attempt to reconstruct a missing Runtime or manufacture historical
samples.

## 1. What the TASE manuscript reports

`paper/clight2rustlight/main_final.tex` reports 24 named programs, one C time
and one Rust time for each, and a "mean overhead" of **1.70x**.  Recomputing
the table gives:

- arithmetic mean of the unrounded `Rust time / C time` ratios: **1.703859x**;
- geometric mean of those ratios: **1.580650x**;
- geometric mean after removing `vmach`, to match the later 23-program
  performance cohort: **1.575428x**.

Thus 1.70x is the arithmetic mean used by the conference text, not the
geometric-mean aggregation used in the SCP study.  The conference table and
the current tracked source set have the same 24 benchmark names, but the
conference table records `vmach` as successful whereas the current strict
pipeline records it as a Runtime failure.

The conference setup states Apple Clang 17.0.0, rustc 1.93.0-nightly, and C
`-O2` / Rust `-O`.  It does not state a warm-up count, repetition count,
execution-order policy, timer, uncertainty estimate, or location of raw
per-run samples.

## 2. Recoverable measurement evidence

The earliest retained `benchmark.py` was added by commit `1a059c8c` on
2026-02-24.  For each program it compiled C, launched the C executable once,
translated and compiled Rust, and launched the Rust executable once.  It used
`time.time()`, captured the whole subprocess execution, rounded each time to
four decimal places, and wrote a single CSV row.  It had no warm-up,
repetition, random interleaving, batching, or uncertainty analysis.  Its
initial flags were C `-O2` and Rust `-O`.

Commit `b90c780b` changed the C flag to `-O3` on 2026-04-03.  The conference
table already appears unchanged in commit `9afc517e` on 2026-04-24, while the
paper still says `-O2`.  This is a confirmed repository/manuscript
inconsistency.  The table's four-decimal formatting and columns are consistent
with the old script, but no retained CSV, checksum, command log, or manuscript
statement links that particular table to a particular invocation of the
script.  We therefore **cannot prove that the conference table was obtained by
exactly one execution per implementation**.  The defensible conclusion is:

> The retained candidate driver performs one C and one Rust execution per
> program, but the original experiment does not provide enough provenance to
> confirm the number of repetitions or a stability analysis for the published
> table.

No raw conference timing log or sample-level archive was found in the bounded
local search.  The manuscript cites Zenodo record `19815920`; its public
metadata describes a 169,054,293-byte `Compcert.zip` published 2026-06-04, but
the archive was not downloaded during this audit.  The local tree contains no
copy from which the table can be independently regenerated.

## 3. Runtime loss and recovery

The relevant facts are recorded in `docs/ptr-recovery.md`:

- `runtime/ptr.rs` existed and compiled on 2026-04-24 but was not tracked by
  Git; by 2026-06-11 a recorded read reported that it was absent.
- No deletion commit or exact deletion operation was found.
- Recovery used blob `3b80c41f21001bdc83983f4fcd98068b705f29a8`, whose
  content matched a 2026-04-10 read, then replayed two uniquely matching
  2026-04-24 patches.
- The recovered 488-line version has SHA-256
  `5b009f7f7ec4f16f74a8dd83723b83770adc0816f7441fb2ff89589bf228de3d`
  and was first committed, together with `callback.rs`, in `0aba520a` on
  2026-10-23.
- The conference table was already present in the 2026-04-24 15:58 commit;
  the two recovered patches are timestamped 16:08 and 16:13 that day.

These facts establish a plausible historical Runtime lineage, not the exact
Runtime source or binary used for the reported measurements.  The recovery
record explicitly cannot exclude unrecorded changes.  Later work also changed
the Runtime substantially: current `ptr.rs` differs from the initial recovered
commit in hundreds of lines and adds cast/owner/checking behavior and fused
APIs.  Consequently:

- it is confirmed that the original Runtime lacked normal Git versioning and
  later went missing;
- it is supported that the recovered source reconstructs an observed
  2026-04-24 version;
- it is **not** established that recovery caused a slowdown, that the recovered
  version exactly generated the TASE table, or that Runtime differences alone
  explain the discrepancy.

## 4. Protocol comparison

| Property | TASE report / retained evidence | SCP study | Evidence classification |
|---|---|---|---|
| Benchmark set | 24 named top-level programs, including `vmach` | common 23 tracked PASS programs; `vmach` excluded after failure | Confirmed, different cohorts |
| C compiler | manuscript: Apple Clang 17.0.0; driver invokes `gcc` | Apple Clang 21.0.0 | TASE command resolution unknown |
| Rust compiler | 1.93.0-nightly | 1.94.0 | Confirmed different |
| C optimization | manuscript: `-O2`; repository driver was `-O3` when table entered Git | `-O3` | Confirmed TASE inconsistency |
| Rust optimization | `-O` | `-O` | Confirmed at source level |
| Runtime source | exact experiment version/checksum unavailable | frozen commit/tag and checksums | TASE unknown |
| Input/workload | benchmark defaults; no per-run manifest | manifest and common workload per block | TASE incompletely recorded |
| Timer/scope | manuscript unspecified; candidate script uses `time.time()` around subprocess | `perf_counter_ns`, external launches and output handling | Candidate evidence only for TASE |
| Warm-up | not stated; candidate script has none | 5 blocks per implementation | TASE unknown for published table |
| Repetitions | not stated; candidate script has one execution | 30 measured blocks | TASE unknown for published table |
| Random interleaving | not stated; candidate script runs C then Rust | seven implementations randomly permuted per block | TASE unknown/likely different, not proven |
| Raw samples | not found locally | retained `raw_samples.csv` and manifests | TASE unavailable |
| Uncertainty | none reported | paired block-bootstrap intervals | Confirmed different |
| Aggregation | arithmetic mean of 24 ratios (1.70x) | geometric mean of 23 ratios | Confirmed different |

Under the requested evidence scale, the TASE result is category 3: a
historical report lacking sufficient reproduction material.  The manuscript /
driver optimization mismatch is a confirmed defect in provenance, but it does
not make every timing entry demonstrably wrong.  The SCP runs are reproducible
under a unified protocol, although they remain exploratory because their
environment gates were not fully controlled.

## 5. Three comparisons that must remain separate

### Absolute Rust versus C performance

For each SCP run this is

`geomean_b(median Rust_b / median C_b)`.

On the common 23-program set, Combined+Fused is **9.020x, 8.920x, and 8.881x**
as slow as C.  The generated Rust therefore remains materially slower than C
under this protocol.

### Benefit of the new optimizations

For each SCP run this is

`1 - geomean_b(median Combined+Fused_b / median Runtime-only_b)`.

It is **36.74%, 37.59%, and 37.48%**.  This is a reduction relative to the
current Runtime-only Rust baseline.  It is not a speedup over C, not a speedup
over TASE, and not evidence that Rust is close to C.

### TASE versus SCP

A strict cross-version comparison would require the same program/input set,
compiler flags and versions, timing protocol, and identifiable translator and
Runtime sources.  Those conditions do not hold.  Even restricting the TASE
table to the same 23 names yields a geometric mean near 1.58x, but this does
not cure the missing protocol and Runtime provenance.  The old 1.70x and the
new roughly 9x therefore cannot establish either a regression or an
improvement between compiler versions.

## 6. Manuscript decision and remaining action

The SCP manuscript uses only the current unified experiments as quantitative
evidence.  It reports both the absolute Combined+Fused/C slowdown and the
relative Combined+Fused/Runtime-only reduction, and states that the conference
number is not a directly comparable baseline.  It does not assign the
discrepancy to Runtime recovery, compiler optimization, or repetition count.

No additional historical experiment is justified without an original
Runtime checksum and raw samples.  A future controlled replication of the
current frozen artifact could strengthen environmental validity, but it would
not reconstruct the TASE experiment.  The bounded historical audit can end
here.
