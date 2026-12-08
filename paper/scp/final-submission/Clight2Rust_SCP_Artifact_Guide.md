# Clight2Rust SCP Artifact Guide

## Artifact identity

- Project: **Clight2Rust**
- Paper: **Hybrid Static Selection and Checked Runtime Access Fusion for
  Lightweight C-to-Rust Translation**
- Public repository: <https://github.com/SJTU-PLV/CompCert>
- Public development branch at handoff:
  `c2rust-light` = `2ac7e7b974340aadb510940dfad0b112fd3ca33b`
- Historical performance implementation:
  `381a7233bdf0543752e3803dd115d88094c6bdde`
- Submission research snapshot:
  `885a797d0461965829ffed83ab71c31e6af48b54`

The historical performance and submission-research snapshots are distinct.
The later snapshot adds proof, cohort-audit, and CaptureSilent authorization
material. The checked Runtime is unchanged, and an instance audit found
byte-identical generated Rust for the common performance cohort; this is test
evidence, not a general printer-equivalence theorem. The locally named tags
`scp-fused-ablation-v1` and `scp-submission-artifact-v1` were not present on the
public remote at handoff, so fixed commit URLs are the authoritative public
identifiers.

This journal article extends the TASE 2026 conference paper “Clight2Rust:
Translating a Subset of C into Safe Rust with a Small Trusted Runtime” (LNCS
16697, pp. 55–72, DOI: 10.1007/978-3-032-30693-7_4). The conference paper
introduced the Clight-to-Rustlight translation and small checked Runtime. The
journal version adds Static-first selection, scoped structure access, Fused
Checked Pointer Access, a bounded refinement model, strict cohort auditing,
and six-configuration ablations.

## Tested platform and dependencies

The final artifact verification used:

- macOS 26.6.2, arm64, Apple M4
- Python 3.13.5
- Apple Clang 21.0.0
- rustc 1.94.0
- OCaml 4.10.0
- Coq 8.12.0
- Menhir 20230608
- CompCert 3.13
- opam switch `rcompcerto`

The compiler build used an x86_64 `ccomp` under Rosetta while generated C and
Rust executables were native arm64. Translation-time measurements therefore
describe this specific environment.

## Source layout

- `clight2rustlight/`, `rustfrontend/`, `driver/`: translation and printing
- `runtime/`: `Ptr<T>` and support Runtime
- `proofs/fused_access/`: abstract models, counterexample, refinement, and
  Rustlight eligibility theorem
- `tests/`: Runtime, correspondence, capture, integration, and regression tests
- `test/c/`: 24 tracked top-level benchmark sources
- `experiments/`: runner, analysis, paired bootstrap, and cohort audit
- `artifact/`: manifest, reproduction guide, readiness report, and historical
  archive checksum index
- `paper/scp/`: manuscript and evidence/audit documents

## Build

Run from the repository root:

```sh
opam exec --switch=rcompcerto -- make -j2 ccomp
```

## Correctness and proof checks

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

opam exec --switch=rcompcerto -- make -C proofs/fused_access clean all
cd proofs/fused_access
opam exec --switch=rcompcerto -- coqchk \
  FusedAccessModel FusedAccessExamples FusedCaptureSemantics
```

The proof Makefile documents the additional project load path required for
`FusedEligibility`. The model proves conditional local refinement; it is not
an end-to-end compiler-correctness theorem or verification of the actual Rust
Runtime.

## Correctness cohort

The authoritative names are the 24 entries in
`experiments/performance_fused_ablation_config.json`. Twenty-three pass in all
six Rust configurations. `vmach` remains a known failure because a
pointer/integer round trip loses allocation provenance; its source also
contains signed-left-shift undefined behavior. It is visible as an explicit
known exclusion and receives no invented timing result.

Use `benchmark.py` with the following flag combinations:

1. no optimization flag;
2. `--static-direct`;
3. `--struct-access`;
4. both preceding flags;
5. `--fused-ptr-access`;
6. all three flags.

## Six-configuration performance command

The historical full-scale command is:

```sh
python3 experiments/performance.py --stage all \
  --config experiments/performance_fused_ablation_config.json \
  --confirm-stable-power \
  --confirm-thermal-stable \
  --confirm-background-load-controlled \
  --experiment-dir .experiments/scp-six-variant-YYYYMMDD
```

The three `--confirm-*` options must only be supplied when the operator has
actually established those conditions. The archived runs did not satisfy the
formal environment gate and correctly record `formal_results=false`. They use
5 warmups, 30 execution samples, 30 compile/translation samples, a 200 ms
batch target, seed 20261024, and seven implementations per randomized block.
The configuration requests 2,000 bootstrap resamples; the reported aggregate
intervals were independently regenerated with 10,000 paired resamples.

## Archived results and reanalysis

Raw archives are not committed to Git. Their local/reviewer-supplementary
locations and SHA-256 values are recorded in
`artifact/historical-performance-index.md`. They comprise:

- P0-2K: `.experiments/scp-six-variant-full-exploratory`
- P0-2L.2: `.experiments/scp-six-variant-replication-20261202`
- P0-3H: `scp-six-variant-controlled-final-r2` in its isolated worktree

With all three archives available:

```sh
python3 experiments/audit_benchmark_cohorts.py \
  p0-2k=.experiments/scp-six-variant-full-exploratory \
  p0-2l2=.experiments/scp-six-variant-replication-20261202 \
  p0-3h=/path/to/scp-six-variant-controlled-final-r2 \
  --output /tmp/cohort-audit.json
cmp /tmp/cohort-audit.json paper/scp/cohort-audit-results.json
```

The common 23-program reductions are 36.7368%, 37.5923%, and 37.4786%.
Cross-date paired samples are never merged.

## Availability statement variants

### A. Use after the fixed source commit is public

> The compiler, checked runtime, proof scripts, tests, and analysis tools for
> this article are publicly available in the Clight2Rust repository at commit
> `2ac7e7b974340aadb510940dfad0b112fd3ca33b`. The implementation used by the
> historical performance runs is preserved at commit
> `381a7233bdf0543752e3803dd115d88094c6bdde`. The three raw performance
> archives are retained unchanged, indexed by checksums in the artifact guide,
> and will be supplied as supplementary material for review. They do not yet
> have a permanent public archive DOI.

This is the version currently used in the manuscript because both commits are
reachable through the public repository.

### B. Use if public access becomes unavailable before submission

> The compiler, checked runtime, proof scripts, tests, and analysis tools will
> be supplied with the manuscript as reviewer supplementary material. The
> three raw performance archives are retained unchanged and indexed by
> checksums in the accompanying artifact guide. The source and raw archives do
> not yet have a permanent public archive DOI and will not be described as
> publicly archived until deposit is complete.

## Licenses and limitations

The repository root `LICENSE` applies to CompCert and must be reviewed before
redistribution; `coqrel/LICENSE` governs that third-party subtree. External
Rust, OCaml, Coq, Python, LaTeX, and system dependencies retain their own
licenses. The artifact does not grant rights beyond those license files.

Known limitations include the unsupported `vmach` provenance pattern,
caller-maintained validity obligations for borrowed/erased pointers, no
complete StaticSplit implementation, no end-to-end semantics theorem, and no
machine-checked correspondence between the OCaml printer/actual Rust Runtime
and the abstract Coq model. The exploratory measurements include process
startup and pipe collection and must not be described as pure algorithm time.

