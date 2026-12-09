# Motivation added for the journal extensions

| Extension | Earlier SCP entry point | New problem-first entry point |
|---|---|---|
| Static-first | Began with the analysis and its decision categories | Starts from a fixed local array that still pays for `Ptr` construction, owner dispatch, offsets, and dynamic checks; asks when native arrays/slices can be used without losing fallback; then presents all-or-nothing evidence and the `sha3`, `almabench`, and `siphash24` cases. |
| Scoped structure access | Introduced `with_mut` as a printer rewrite | Shows baseline full-structure load--modify--store for a single scalar field, explains copying/writing unrelated fields, then introduces a one-statement scoped mutation with RHS evaluated before borrowing. |
| Fused checked access | Named fusion before explaining the cost | Shows `p.clone().offset(d).load(0)`/store, identifies the short-lived owner clone/drop, then explains why offset failure, access failure, RHS order, keepalive, and capture prevent an unchecked algebraic rewrite. |
| Local Rocq refinement | Listed theorem names and model components | Starts with the concrete closure-capture/Drop counterexample, derives `CaptureSilent`, and only then states the conditional trace/result refinement and its model--implementation limits. |

The “after” wording is in the four journal source files and does not alter the
conference pointer motivation. It adds no benchmark-specific trigger or
unmeasured causal claim.

