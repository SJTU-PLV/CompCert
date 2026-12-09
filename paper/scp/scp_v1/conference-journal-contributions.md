# Conference foundation and journal extensions

| Technical item | TASE foundation | SCP extension/evidence |
|---|---|---|
| Clight-to-Rustlight translation | Bottom-up Rocq definition, four translation levels, Rustlight target | Retained unchanged as system foundation; no new end-to-end theorem claimed |
| Checked pointer Runtime | `Ptr<T>` motivation and Runtime-first load/store/offset/cast strategy | Current owner/check semantics audited; unsupported optimization cases retain it |
| Pointer examples | Mutable aliasing, pointer arithmetic, lifetime extension | Retained as the motivation for fallback |
| Static representation | Split Trees discussed as a research direction, but production status overstated | Conservative StaticDirect and read-only slice selection; 5/23 allocation candidates; no general StaticSplit |
| Structure access | Baseline whole-value field update | Restricted one-statement `with_mut` optimization |
| Derived pointer access | Baseline temporary derived `Ptr<T>` | `load_at`/`store_at_with` checked fusion with capture-aware eligibility |
| Formal evidence | Translation definition in Rocq | Standalone local refinement model, checked counterexample, conditional theorem; no implementation or end-to-end correctness proof |
| Correctness evaluation | Earlier output comparison with obsolete success claim | 24 tracked programs, 23 strict passes, documented `vmach` failure |
| Performance evaluation | Historical 1.70x table under non-reconstructable protocol | Three exploratory common-cohort replications, six-variant ablation, raw samples, paired bootstrap, coverage and profiling evidence |

