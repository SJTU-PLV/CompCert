# Artifact reproduction

Run commands from the repository root. The full performance experiments are
not required to verify the published aggregate numbers.

## 1. Build

```sh
opam exec --switch=rcompcerto -- make -j2 ccomp
```

## 2. Unit and integration verification

```sh
python3 -m unittest discover -s tests -v
sh tests/test_runtime_ptr.sh
sh tests/test_runtime_fused_correspondence.sh
sh tests/test_fused_capture.sh
sh tests/test_fused_ptr_access.sh
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_static_direct.sh
sh tests/test_static_split.sh
sh tests/test_struct_access.sh
```

## 3. Machine-checked proof prototype

```sh
opam exec --switch=rcompcerto -- make -C proofs/fused_access clean all
cd proofs/fused_access
opam exec --switch=rcompcerto -- coqchk \
  FusedAccessModel FusedAccessExamples FusedCaptureSemantics
# FusedEligibility uses the project load path documented by its Makefile.
```

Each proof file also prints the assumptions of its key theorem during `coqc`.
The exact `coqchk` flags for `FusedEligibility` are the `PROJECT_COQFLAGS` in
`proofs/fused_access/Makefile`.

## 4. Correctness cohort

Use the 24 names in `experiments/performance_fused_ablation_config.json` rather
than recursively adding ignored files. Run `benchmark.py` once for each flag
set: no flag, `--static-direct`, `--struct-access`, both, `--fused-ptr-access`,
and all three. Expected result for every configuration: 23 `PASS` and the
documented `vmach` `RUST_RUNTIME_FAIL`.

## 5. Reanalyse archived performance data

The archives are intentionally outside Git. With the three paths available:

```sh
python3 experiments/audit_benchmark_cohorts.py \
  p0-2k=.experiments/scp-six-variant-full-exploratory \
  p0-2l2=.experiments/scp-six-variant-replication-20261202 \
  p0-3h=/path/to/Compcert-p03h-controlled/.experiments/scp-six-variant-controlled-final-r2 \
  --output /tmp/cohort-audit.json
cmp /tmp/cohort-audit.json paper/scp/cohort-audit-results.json
```

This recomputes each run independently on the common 23-program cohort and
does not merge paired samples across dates.

## 6. Build the manuscript

```sh
cd paper/scp
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The current document is a technical `article` draft. Migration to the current
official SCP template remains a submission task.
