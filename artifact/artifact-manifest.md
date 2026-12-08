# Clight2Rust SCP submission artifact manifest

## Two provenance layers

This artifact deliberately separates two versions.

1. **Historical Performance Artifact.** Tag `scp-fused-ablation-v1` peels to
   commit `381a7233bdf0543752e3803dd115d88094c6bdde`. The three archived runs were
   produced from this implementation. Their manifests all record
   `formal_results=false`; they are full-scale exploratory measurements, not
   controlled formal experiments.
2. **Submission Research Artifact.** Commit
   `885a797d0461965829ffed83ab71c31e6af48b54` introduced the compiler plus the
   later cohort gate, CaptureSilent authorization, Coq models, correspondence
   tests, and manuscript. The public `c2rust-light` handoff commit is
   `2ac7e7b974340aadb510940dfad0b112fd3ca33b`. Historical measurements are
   referenced and reanalysed, never represented as reruns of these later
   snapshots. The locally named submission/performance tags were not present
   on the public remote at final handoff, so public fixed commit URLs are the
   authoritative identifiers.

The Rust runtime is unchanged between the two layers. The semantic compiler
change after the performance tag is the conservative `is_capture_silent_rhs`
guard in `rustfrontend/PrintRustlight.ml`. An instance audit found byte-identical
generated Rust for the existing performance cohort, but this is test evidence,
not a general printer-equivalence theorem.

## Platform and toolchain used for the final verification

- macOS 26.6.2 (25G83), arm64, Apple M4
- Python 3.13.5
- Apple Clang 21.0.0
- rustc 1.94.0
- OCaml 4.10.0
- Coq 8.12.0
- Menhir 20230608
- CompCert 3.13
- opam switch: `rcompcerto`

## Source layout

- `clight2rustlight/`, `rustfrontend/`, `driver/`: translation and printing
- `runtime/`: checked pointer and support runtime
- `proofs/fused_access/`: independent fused-access models, counterexample,
  refinement theorems, and Rustlight eligibility checker
- `tests/`: Runtime, correspondence, capture, integration, and regression tests
- `experiments/`: performance runner, analysis, bootstrap, and cohort auditing
- `paper/scp/`: manuscript, tables, figures, claim map, and audit reports
- `artifact/`: this manifest, reproduction recipe, readiness report, and
  historical archive index

Generated binaries, Coq objects, LaTeX products, caches, and `.experiments/`
archives are not committed in the Submission Research Artifact. A separate
reviewer-supplementary ZIP contains only the irreplaceable CSV/JSON experiment
records, not the regenerable prepared binaries.

## Benchmark cohorts

Git tracks 24 top-level sources under `test/c`: 23 pass end-to-end and `vmach`
is the known Runtime failure. The common performance cohort contains those 23
passing programs. P0-2K and P0-2L.2 additionally measured an ignored, untracked
`example.c`; the common-cohort analysis excludes it. The exact list and results
are in `paper/scp/cohort-audit-results.json` and
`paper/scp/scp-benchmark-cohort-audit.md`.

## Proof scope

The proof sources contain no `Admitted`, `Axiom`, `Conjecture`, or replacement
core `Parameter`. `coqchk` succeeds and the printed assumptions of the main
theorems are closed. These theorems concern explicit abstract semantics and an
AST-level eligibility predicate. They do **not** verify the Rust implementation,
the OCaml printer, or end-to-end C-to-Rust semantic preservation. See
`paper/scp/scp-runtime-correspondence.md` and
`paper/scp/scp-capture-silent-eligibility.md`.

## Key checksums at artifact creation

- historical `runtime/ptr.rs`: `be6a36b307322569ec3d42d53d08a634a7e7b51e8bc102a9f261327bf4b49291`
- current experiment configuration:
  `7a4ed515202d21968ead6f9133f6f9ae4cee432a19bbbb6df6c6bb7f26070f32`
- current `ccomp` before the final commit:
  `4dd551889b3ea5110e07142b46547f2cf2d8e1b04257ab16d522c65de43ac69c`

Final delivery-file checksums are recorded in
`paper/scp/final-submission/SHA256SUMS.txt`.

## Known limits

- no end-to-end semantic-preservation theorem;
- Runtime-to-model correspondence remains a documented proof obligation;
- borrowed lifetimes, raw pointer validity, erased-layout validity, and Rust
  closure elaboration are partly trusted;
- `vmach` loses provenance through a pointer/integer round trip and also
  contains signed-left-shift undefined behavior;
- StaticSplit is an audited future direction, not an implemented contribution;
- all three complete performance runs are exploratory (`formal_results=false`).
