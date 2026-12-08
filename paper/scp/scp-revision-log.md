# P0-3G revision log

## P0-3O conference-content integration

| Item | Action | Rationale |
|---|---|---|
| TASE workflow figure | Substantially redrawn as the current hybrid architecture | Adds OCaml analysis, Required Range/Access Decision, native and Runtime paths, checked optimizations, proof boundary, and unconnected Split Tree |
| Clight/Rustlight syntax material | Condensed into a C→constructor-level Rustlight→abridged Rust example | Preserves the place/value insight without copying stale full grammars or pretending schematic code is exact output |
| Four translation phases | Retained and source-linked in Baseline Translation | Still accurately explains the conference foundation |
| Pointer owner/offset motivation | Merged with the current owner table and Runtime discussion | Old single-`Rc<RefCell>` diagram no longer covers all owner variants |
| Split Tree, 100% PASS, 1.70× table, stale Runtime listings | Omitted or retained only as audited history | These do not describe the frozen implementation or current measurement protocol |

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
| TASE 1.70x and SCP roughly 9x could be read as one comparable time series | Abstract, Introduction, Evaluation, Limitations, Conclusion and claim map | Defined absolute Rust/C slowdown separately from the relative Combined+Fused/Runtime-only reduction; added a bounded historical-provenance audit | Conference table/script history, Runtime recovery record and frozen SCP raw archives |
