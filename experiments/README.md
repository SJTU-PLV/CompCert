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
