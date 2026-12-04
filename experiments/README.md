# Clight2Rust SCP performance framework

This directory contains the P0-2 performance infrastructure. It does not
change `benchmark.py`: that script remains the correctness-first regression
runner. Performance data are written below the repository's ignored
`.experiments/` directory.

## Stages

`performance.py` supports independently restartable stages:

1. `prepare`: build C, translate, build Rust, run both, and require exact
   stdout/exit-code/declared-file equality. It also verifies executable
   architecture. Prepared binaries are retained.
2. `compile`: measure C compilation, Clight2Rust translation, and Rust
   compilation separately in fresh directories.
3. `execute`: calibrate a common per-benchmark batch size, perform warmups,
   then record interleaved C/Rust measurements with `perf_counter_ns()`.
4. `analyze`: regenerate `summary.csv`, `summary.json`, and
   `paper_table.csv` entirely from `raw_samples.csv` and saved metadata.

`all` runs all four stages. A later stage refuses a configuration different
from the one recorded in `manifest.json`.

## Four-variant ablation mode

`performance_ablation_config.json` adds an ordered `rust_variants` mapping.
Each value is a list of flags passed to `ccomp -drustlight` (never to rustc):

```json
{
  "runtime_only": [],
  "static_first": ["-fstatic-direct"],
  "struct_access": ["-fstruct-access"],
  "combined": ["-fstatic-direct", "-fstruct-access"]
}
```

Every variant has a separate generated `.rs`, executable, run directory and
preflight record. Each warmup/measurement block contains C plus all configured
variants in a seeded random order. A single common batch size is calibrated
for all implementations, so every sample performs the same number of fresh
process launches. `implementation`, `block`, and `order_in_block` preserve the
actual order in `raw_samples.csv`.

Translation and Rust compilation phases are named, for example,
`translation:static_first` and `rust_compile:static_first`; C compilation is
recorded only once per repetition. Variant summaries use ratio of medians for
the headline slowdown. Bootstrap intervals resample complete paired blocks;
`paired_median_ratio_*` is separately named and means the median of per-block
ratios.

Dry-run command (always non-formal):

```sh
python3 experiments/performance.py --stage all --smoke \
  --config experiments/performance_ablation_config.json \
  --only almabench --only nbody --only sha3 --only siphash24 \
  --warmups 1 --repetitions 3 --compile-repetitions 1 \
  --batch-target-ms 20
```

The legacy configuration has no `rust_variants`; it continues to emit exactly
the historical `c`/`rust` implementations and legacy summary columns.

## Smoke test

This validates the framework and is explicitly marked non-formal:

```sh
python3 experiments/performance.py --smoke \
  --only fib --only sha1 --only qsort \
  --warmups 1 --repetitions 3 --compile-repetitions 1 \
  --batch-target-ms 20
```

The shorter 20 ms batch target is only for framework testing. Its numbers
must not be cited as SCP performance results.

## Formal run

Review and freeze `performance_config.json` before execution. With its
defaults, the formal command is:

```sh
python3 experiments/performance.py --stage all
```

For the four-variant experiment, review the environment confirmations in the
ablation config and run:

```sh
python3 experiments/performance.py --stage all \
  --config experiments/performance_ablation_config.json \
  --confirm-stable-power --confirm-thermal-stable \
  --confirm-background-load-controlled
```

In multi-variant mode `formal_results` additionally requires explicit `true`
operator confirmations for stable power, thermal stability, and controlled
background load. Automatic observations are recorded at the start and end,
but are not treated as proof of a controlled environment.

Formal completeness is defined by the configuration's explicit
`expected_benchmarks` list, not by a hard-coded source count.  The manifest
records expected and selected names, known exclusions, and the eventual PASS,
excluded, failed, and performance-eligible sets.  A full non-smoke run with a
declared mismatch stops with the exact missing and unexpected names.  Legacy
configurations without this field remain executable, but cannot implicitly
satisfy the formal cohort gate.  `--smoke` and explicit `--only` subsets record
the mismatch and remain non-formal rather than pretending to cover the full
cohort.

The default is 5 warmups, 30 execution samples, 30 compile/translation
samples, a fixed seed, and a 200 ms minimum target for the faster executable
in each pair. A 10-second predicted batch cap prevents a very slow counterpart
from turning one sample into an unbounded run; the manifest records when that
cap prevents the faster side from reaching 200 ms. `vmach` remains visible as
`EXCLUDED_KNOWN_FAILURE`; it has no
invented timing or slowdown.

To run stages separately:

```sh
python3 experiments/performance.py --stage prepare \
  --experiment-dir .experiments/scp-performance-YYYYMMDD
python3 experiments/performance.py --stage compile \
  --experiment-dir .experiments/scp-performance-YYYYMMDD
python3 experiments/performance.py --stage execute \
  --experiment-dir .experiments/scp-performance-YYYYMMDD
python3 experiments/analyze_performance.py \
  .experiments/scp-performance-YYYYMMDD
```

## Timing interpretation

Batch mode repeatedly starts the executable as an external process. A sample
stores both total nanoseconds and `total / batch_size`. This includes process
startup, program execution, and stdout/stderr pipe collection. It is not
reported as pure in-process algorithm time. C and Rust use the same workload,
inputs, batch size, timeout, and correctness expectations.

The historical-compatible profile preserves `gcc -O3` and `rustc -O` so its
correctness behavior can be compared with the established baseline. The full
commands and all unspecified toolchain defaults are recorded; the profile
does not claim that the two optimization pipelines are equivalent.

The current `ccomp` is x86_64 and runs through Rosetta on this arm64 host.
`manifest.json` detects and records this. Translation timing must be reported
as x86_64/Rosetta and must not be directly interpreted as native compiler
performance. Prepared C and Rust executables must have the same detected
architecture before execution samples are accepted.

Compilation and execution CSV files are checkpointed after each benchmark, so
an interrupted long run retains completed raw rows. A partial dataset remains
invalid for aggregate reporting because analysis checks the expected sample
count.
