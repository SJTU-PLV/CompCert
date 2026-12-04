# Submission readiness

## Completed

- frozen historical performance implementation and immutable tag;
- latest compiler with conservative CaptureSilent store authorization;
- 23/24 tracked correctness cohort across six Rust configurations;
- independent Coq fused-access models, observable capture counterexample,
  conditional refinement, and Rustlight AST eligibility predicate;
- Runtime correspondence and integration tests;
- three independently archived full-scale exploratory runs and reproducible
  common-cohort reanalysis;
- complete English technical manuscript, claim/source map, tables, and figures;
- explicit separation between theorem, implementation evidence, tests, and
  trusted assumptions.

## Submission blockers

1. Migrate the draft to the currently required official SCP author template
   after verifying the journal instructions.
2. Obtain advisor review of novelty, proof boundary, and whether exploratory
   (uncontrolled) performance evidence is acceptable as the main evaluation.
3. Decide whether to run one controlled performance replication. Existing
   results are reproducible and consistent, but all manifests truthfully say
   `formal_results=false`.

## Important non-blocking future work

- an end-to-end Clight-to-generated-Rust preservation theorem;
- mechanized correspondence from the actual Rust Runtime and OCaml printer to
  the abstract fused-access semantics;
- richer StaticSplit/alias analysis;
- support for pointer/integer provenance patterns such as `vmach`.

## Evidence grade

- **Kernel checked:** abstract Coq refinement and eligibility theorems.
- **Code/test evidence:** Runtime correspondence, printer guards, generated-code
  identity on the audited corpus, and six-configuration differential tests.
- **Empirical exploratory evidence:** three complete performance archives on a
  common 23-program cohort.
- **Not established:** whole-compiler semantic preservation, complete Rust
  memory safety, or controlled-environment performance generality.

The package is suitable for technical advisor review now. It is not yet a
camera-ready SCP submission artifact.
