# P0-3G revision log

| Pre-review problem | Location changed | Revision | Evidence/reason |
|---|---|---|---|
| Abstract implied a strong independent refinement proof | `main.tex` | Recast as kernel-checked equality in a factored model; stated shared final relation | `FusedAccessModel.v`: shared `check_common`; computational proofs |
| Contribution list overstated formal evidence | `sections/introduction.tex` | Recast as model/specification validation, not Runtime verification | Exact theorem and proof bodies |
| Alignment sounded like a repeated access check | Introduction | Clarified cast-time alignment invariant | `runtime/ptr.rs`; Runtime correspondence audit |
| Fused novelty resembled ordinary temporary elimination | Checked Optimizations | Explained failure order, owner liveness and RHS ordering constraints | `Ptr::offset`, `store_at_with` |
| Required Range omitted nonempty-access precondition | Static-first | Required nonempty `I_p` before `min/max` | `StaticAccessAnalysis.ml` |
| Compiler checks could be read as proved source facts | Static-first | Changed to attempted checks and repeated lack of soundness theorem | No Static-first theorem exists |
| Model/proof weakness was hidden | Refinement | Described shared checker, isomorphic branches and computational proof | Coq definitions/proof scripts |
| Eligibility theorem appeared to validate printer | Refinement and theorem table | Stated eligibility premise is unused and OCaml implementation unproved | `eligible_*_refines` |
| Runtime audit wording was too strong | Refinement | Replaced “confirms correspondence” with matching-code-path evidence | Audit/tests are not proof |
| First run looked tied to frozen commit | Evaluation | Added same-checksum but dirty-worktree qualification | P0-2K/P0-2L.2 records |
| Limitations omitted definitional proof weakness | Limitations and Conclusion | Added explicit shared-checker caveat | Coq source audit |
| Closest ownership/aliasing work was absent | Related Work and bibliography | Added Zhang et al. CAV 2023 and Emre et al. OOPSLA 2023 | Verified publisher/DOI records |
| Fromherz/Protzenko title/year mismatched local PDF | Bibliography | Corrected to *Compiling C to Safe Rust, Formalized* (2024) | Local PDF metadata and arXiv:2412.15042 |
| Benchmark count was treated as a fixed 25-source cohort | Abstract, Introduction, Evaluation, Limitations, Conclusion, result tables and figure | Separated the legacy 25-source dirty-worktree cohort from the frozen 24-source tracked cohort; recomputed all three runs on their common 23-program performance set | Three manifests/raw CSVs, Git inventory, and `scp-benchmark-cohort-audit.md` |
| Formal gate used `source_count == 25` | `experiments/performance.py`, six-variant configuration and tests | Replaced the count with an explicit expected-name set and exact missing/unexpected diagnostics; legacy configurations remain runnable but cannot satisfy the cohort gate implicitly | Unit tests and declared 24-source frozen cohort |
