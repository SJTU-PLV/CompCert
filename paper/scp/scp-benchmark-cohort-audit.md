# P0-3H.1 benchmark cohort audit

## Executive finding

The three six-variant archives are complete for the cohorts that they actually
selected, but they do not all contain the same cohort.  P0-2K and P0-2L.2 each
selected 25 top-level source files and measured 24 successful programs after
excluding `vmach`.  P0-3H ran from a clean detached worktree, selected 24
tracked top-level source files, and measured 23 successful programs after the
same exclusion.  The difference is `test/c/example.c`.

`example.c` is ignored by the repository's `test/c/` ignore rule, has SHA-256
`a46b8dbf68d93f883517b1deaeac0774711e843c5c2fa797e7348778217d22e3`,
and has no Git history.  It was present in the original dirty working tree and
therefore entered the first two archives, but it is absent from commit
`381a7233bdf0543752e3803dd115d88094c6bdde` and from the clean P0-3H worktree.

The tracked nested file `test/c/c2rust/test.c` is a different program.  Neither
`benchmark.py` nor `experiments/performance.py` recursively scans for sources;
both deliberately use top-level `glob("*.c")`.  The nested file has therefore
never been part of these three performance cohorts.

## Source inventories

The frozen commit contains 25 C files below `test/c/` recursively:

- 24 top-level files used by the current benchmark discovery rule;
- one nested file, `test/c/c2rust/test.c`, outside that rule.

The historical working directory contained one additional ignored top-level
file, `example.c`.  Thus the phrase "25 benchmarks" referred to 25 top-level
files in that particular working tree, not to a cohort fully represented by
the frozen commit.

No duplicate benchmark stems occur in any archive.  `example` is the only
performance benchmark present in P0-2K/P0-2L.2 and absent from P0-3H.  The
common performance cohort is:

`aes`, `almabench`, `binarytrees`, `bisect`, `chomp`, `fannkuch`, `fft`,
`fftsp`, `fftw`, `fib`, `integr`, `knucleotide`, `lists`, `mandelbrot`,
`nbody`, `nsieve`, `nsievebits`, `perlin`, `qsort`, `sha1`, `sha3`,
`siphash24`, and `spectral`.

## Archive completeness

| Archive | Selected | PASS/performance | Excluded | Formal execution samples | Complete measured blocks | Compile/translation samples |
|---|---:|---:|---|---:|---:|---:|
| P0-2K | 25 | 24 | `vmach` | 5,040/5,040 | 720/720 | 9,360/9,360 |
| P0-2L.2 | 25 | 24 | `vmach` | 5,040/5,040 | 720/720 | 9,360/9,360 |
| P0-3H | 24 | 23 | `vmach` | 4,830/4,830 | 690/690 | 8,970/8,970 |

P0-3H is not missing samples: its smaller counts exactly match its 23-program
performance cohort, six Rust variants plus C, 30 measured blocks, and 30
compile/translation repetitions.  All three archives record
`formal_results=false`.

## Common-cohort reanalysis

Each run was independently recomputed on the 23-program intersection.  Blocks
were paired only within the same run; samples from different dates were never
combined.  Confidence intervals use 10,000 within-run paired block-bootstrap
resamples with seed 20261024.

| Configuration | P0-2K | P0-2L.2 | P0-3H |
|---|---:|---:|---:|
| Runtime-only | 14.2574× | 14.2932× | 14.2048× |
| Static-first | 13.7783× | 13.8449× | 13.7529× |
| Struct-access | 14.0695× | 14.0106× | 14.0064× |
| Combined | 13.6068× | 13.5994× | 13.5488× |
| Fused-only | 9.5894× | 9.4877× | 9.4503× |
| Combined+Fused | 9.0197× | 8.9201× | 8.8811× |
| Combined+Fused improvement | 36.7368% | 37.5923% | 37.4786% |
| 95% paired bootstrap CI | [36.4153%, 36.9743%] | [37.0911%, 37.9131%] | [37.4281%, 37.5273%] |

The original 24-program P0-2K and P0-2L.2 aggregate files are retained
unchanged.  Their lower slowdown aggregates include `example`, whose C and
Rust times are both short and whose slowdown is close to one.  Removing it for
the common-cohort comparison raises both Runtime-only and Combined+Fused
geometric means, while the relative benefit remains consistent across runs.

The machine-readable audit is `paper/scp/cohort-audit-results.json`; it can be
regenerated without touching an archive using
`experiments/audit_benchmark_cohorts.py`.

## Gate defect and repair

The old formal gate checked `source_count == 25`.  This encoded a transient
working-tree count rather than a named, reproducible cohort.  It could neither
identify a missing source nor distinguish tracked sources from ignored files.

The repaired interface adds `expected_benchmarks` to the experiment
configuration.  The performance driver now records:

- the expected and selected benchmark names;
- exact missing and unexpected names;
- declared known exclusions;
- preflight PASS, excluded and failed sets;
- the actual performance-eligible set.

A declared mismatch is rejected before preparation with the concrete missing
and unexpected names.  Legacy configurations remain executable but cannot
satisfy the formal cohort gate until they declare an expected set.  The current
six-variant configuration declares the 24 tracked top-level sources, including
the known `vmach` exclusion.  This repair changes no benchmark, PASS rule,
sample, or historical manifest.

## Interpretation for the manuscript

The auditable correctness statements are now cohort-specific:

- legacy dirty-working-tree cohort: 24 agreements among 25 selected top-level
  sources, including the untracked `example`;
- frozen tracked cohort: 23 agreements among 24 tracked top-level sources;
- comparable performance cohort: the 23 programs common to all three runs.

These are fixed-input differential results, not a semantic-preservation or
memory-safety theorem.  The three runs are full-scale exploratory evidence,
not controlled formal results.
