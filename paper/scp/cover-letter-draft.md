# Cover letter draft

Dear Editors of *Science of Computer Programming*,

Please consider our manuscript, **“Hybrid Static Selection and Checked Runtime Access Fusion for Lightweight C-to-Rust Translation,”** for publication as a research article in *Science of Computer Programming*.

The manuscript studies a practical tension in C-to-Rust migration: native Rust arrays and slices are efficient but require strong static evidence, whereas difficult C aliasing and provenance patterns require a conservative representation. Clight2Rust combines a checked pointer runtime with allocation-level Static-first selection. The journal extension additionally introduces scoped structure access and Fused Checked Pointer Access, which reduces temporary owner construction while retaining the runtime's checked arithmetic, bounds, layout, and dynamic-borrow paths.

This article extends our TASE 2026 conference paper, *“Clight2Rust: Translating a Subset of C into Safe Rust with a Small Trusted Runtime.”* The conference paper introduced the Clight-to-Rustlight translation and the `Ptr<T>` runtime. The submitted manuscript adds the Static-first analyses and explicit access decisions, the two checked runtime-preserving optimizations, strict benchmark and cohort infrastructure, a six-configuration ablation with independent replications, and a machine-checked but deliberately local refinement study. The conference paper is cited and the relationship is stated explicitly in the manuscript. **[ALL AUTHORS TO CONFIRM: this manuscript is not under consideration elsewhere.]**

The formal result is intentionally bounded: Coq checks refinement properties of an abstract fused-access model and an AST-level eligibility judgment, but we do not claim an end-to-end semantic-preservation theorem or a verification of the complete Rust runtime and OCaml printer. Likewise, the evaluation reports tested agreement for 23 of 24 tracked programs, with one documented provenance-related failure. Three independent full-scale exploratory runs on their common 23-program performance cohort place the combined configuration at 8.881--9.020 times C execution time and observe a 36.7--37.6% reduction in geometric-mean execution time relative to the current Runtime-only Rust baseline. Their manifests remain explicitly marked `formal_results=false`. The conference performance report used a different and incompletely recoverable protocol and is not treated as a cross-version baseline.

The accompanying artifact identifies separate historical-performance and submission-research snapshots and includes source code, proof scripts, regression tests, cohort auditing tools, raw-data indices, and reproduction instructions. A permanent public artifact URL will be added after archival deposit: **[ARTIFACT URL / DOI TO BE INSERTED]**.

**[AUTHORS TO COMPLETE AND APPROVE: author, funding, competing-interest,
conference-copyright, and any applicable generative-AI declarations.]**
Correspondence concerning this manuscript should be addressed to
**[CORRESPONDING AUTHOR, AFFILIATION, AND EMAIL]**.

Thank you for your consideration.

Sincerely,

**[AUTHOR NAMES]**
