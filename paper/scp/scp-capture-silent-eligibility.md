# CaptureSilent authorization for fused Rustlight stores

## 1. Implemented judgment

The fused-store printer now calls `is_capture_silent_rhs target_ty rhs` in
addition to checking the derived pointer.  Authorization requires:

1. target and Rustlight RHS result types are `Tint`, `Tlong`, or `Tfloat`;
2. the RHS is `Epure pe`, never `Emoveplace`;
3. `pe` is recursively composed of constants, globals, `sizeof`, place reads,
   tag checks, unary/binary operations, casts, and dereferences;
4. an explicit `Eref` is rejected;
5. places are local/field/dereference/downcast/index/parenthesized chains;
6. `Ppair` and any future unrecognized constructor are rejected.

The judgment is about **closure construction**, not body purity.  A pointer
local used by `Ederef` or a pointer-to-integer cast is captured by shared
reference by the non-`move` closure; `Ptr::load`, `clone`, casts, arithmetic,
and possible panic occur when the body runs, after `resolved_offset`.  The
checker therefore permits such expression trees but rejects ownership-moving
`Emoveplace` and explicit reference construction.  Calls cannot occur in
Rustlight `expr`; SimplExpr emits them as preceding `Scall` statements.

Unknown syntax fails closed and increments `fallback_capture_rhs`.  The old
`offset(...).store(...)` path remains unchanged.

## 2. Evidence from the real pipeline

`Clight2Rustlight.transl_stmt` translates every Clight `Sassign` RHS as
`Epure pe`.  `SimplExpr.transl_expr` lowers a source `Ecall` to an `Scall` plus
an `Etempvar`; Rustlight keeps `Scall` separate from `expr`.  Thus the ordinary
C translation path cannot introduce `Emoveplace` or a call into the fused RHS.

Targeted integration tests establish:

- literals, locals, arithmetic, casts, repeated reads, and extracted calls
  retain fused generation;
- the API-level Drop-order counterexample remains reproducible independently;
- an explicit `Eref` under pointer-to-integer conversion is classified as
  `fallback_capture_rhs` and emits no `store_at_with`;
- aggregate/non-Copy stores and complex pointer expressions keep their prior
  fallback behavior.

No current Clight-generated fused store was found that can move an owned
Drop-bearing Rust value into its closure.

## 3. Instance audit

The audit translated every top-level C source in the working tree with the old
and new compilers.  It observed:

| Metric | Before | With CaptureSilentRHS |
|---|---:|---:|
| Fused loads | 350 | 350 |
| Fused stores | 192 | 192 |
| New capture-RHS fallback | n/a | 0 |
| Generated Rust files changed | n/a | 0 of 25 |

The ignored `example.c` contributes no fused accesses.  Therefore the frozen
tracked 24-source cohort has the same 350 loads and 192 stores.  The negative
`explicit_ref_fallback.c` test adds one intentional capture fallback and is not
part of the benchmark cohort.

This is instance-level evidence.  It is not a universal proof about all future
Rustlight inputs.

## 4. Coq connection

`proofs/fused_access/FusedEligibility.v` imports the actual `Rustlight.expr`,
`pexpr`, `place`, and `Rusttypes.type` definitions.  Its fuel-bounded checker
mirrors the OCaml structural rules and proves:

- `capture_silent_rhs_is_pure_primitive`: acceptance implies primitive target
  and result types, an `Epure` RHS, and recursive syntax acceptance;
- `capture_silent_rhs_rejects_move`: every `Emoveplace` is rejected;
- executable positive examples for literal and arithmetic RHSs;
- executable negative examples for explicit reference and aggregate move;
- `rustlight_eligible_store_refines`: accepted syntax yields the P0-3I
  projected trace/result refinement, provided a separate Rust elaboration
  correspondence maps the accepted syntax to `capture_silent`.

The final premise is intentional.  Rustlight has no semantics for Rust closure
capture inference, reference creation, Drop, or unwind.  Defining every
accepted AST as silent inside Coq would merely hide that missing link.  The
theorem therefore establishes a checked AST boundary and uses, rather than
eliminates, the remaining language-correspondence obligation.

All proof modules compile under Coq 8.12, `coqchk` succeeds, and `Print
Assumptions` reports `Closed under the global context`.  No `Admitted`, `Axiom`,
or `Conjecture` was added.

## 5. OCaml/Coq correspondence gap

The OCaml and Coq checkers follow the same constructor policy, but no extraction
or theorem proves their implementations extensionally equal.  Additional gaps
are:

- the Coq checker uses explicit fuel while the OCaml recursion is structural;
- Rust closure elaboration is an external correspondence premise;
- the proof does not connect Clight evaluation to Rustlight expression
  evaluation or the printed Rust program;
- full printer correctness and Runtime owner correctness remain unproved.

Consequently the accurate claim is “a structurally checked authorization with
a machine-checked conditional refinement,” not “a verified printer.”

## 6. Version and historical experiments

`PrintRustlight.ml` changed by adding the explicit guard and a diagnostic
counter, so this is a new source version after `scp-fused-ablation-v1`.
However, all 25 audited generated Rust files are byte-for-byte unchanged and
the 23-program performance cohort retains every fused store hit.  The historical
performance artifacts therefore still measure the generated programs produced
by this version, although their manifests correctly remain tied to the frozen
commit.  No new performance claim or retagging is made.
