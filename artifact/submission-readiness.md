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
- Elsevier `elsarticle` submission PDF, independently buildable flat source
  archive, cover letter, Highlights, artifact guide, and checksum manifest;
- final TASE proceedings citation (LNCS 16697, pp. 55--72, DOI
  `10.1007/978-3-032-30693-7_4`);
- explicit separation between theorem, implementation evidence, tests, and
  trusted assumptions.

## Submission blockers

1. Obtain final approval from every author and confirmation that the manuscript
   is not under consideration elsewhere.
2. Select the reviewer-supplementary delivery route for the raw performance
   archive, or deposit it permanently and insert the real DOI.
3. Confirm any publisher permission required for the redrawn architecture
   figure adapted from the TASE conference paper.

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

The package is suitable for final advisor review and Editorial Manager upload
after the three author-controlled blockers above are resolved. A controlled
performance replication remains desirable but is not represented as completed
and is not required to reproduce the stated exploratory analyses.
