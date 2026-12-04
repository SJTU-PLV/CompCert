# Fused store closure-capture audit

## 1. Result in one sentence

Unrestricted `store_at_with` rewriting is not semantics preserving when closure
capture or destruction is observable.  A direct Runtime-API reproducer changes
`Drop` order on offset overflow.  The current Clight-to-Rustlight pipeline does
not generate that reproducer: calls are extracted into statements and a fused
primitive store leaves only a primitive RHS expression in the closure.  This
is source-audit and test evidence, not a proof of the OCaml printer.

No Runtime or printer code was changed.  The safe paper claim is conditional:
fused store refinement requires **CaptureSilent** in addition to stable base,
pure delta, a well-formed owner, and a primitive `Copy` stored value.

## 2. Three evidence levels

### A. Rust-language possibility

The generated spelling is non-`move`:

```rust
p.store_at_with(delta, || rhs)
```

Nevertheless, a non-`move` closure captures a local by value when its body
moves that local.  Closure construction is an argument-evaluation step and
therefore precedes `store_at_with`'s `resolved_offset`.  If offset resolution
panics, the already-created closure is destroyed during unwinding.  The legacy
expression does not evaluate or move the RHS before the same offset failure.

### B. Runtime-API reproducer

`tests/fused_capture/capture_drop_order.rs` creates a pointer whose next offset
overflows and an RHS that moves a `Token` with observable `Drop`.  It observes:

```text
legacy: guard, captured
fused:  captured, guard
```

The difference is not a changed memory write—the offset rejects both paths—but
an unwind/drop-order difference caused by capture before the check.  This is a
real counterexample to applying the public API transformation to arbitrary Rust
RHS expressions.

### C. Current printer reachability

The audited Rustlight grammar has two RHS forms: `Epure pexpr` and
`Emoveplace(place,ty)`.  Calls are separate `Scall` statements; SimplExpr
extracts a source-level call before the assignment.  The printer emits a fused
store only when the pointee/target type is `Tint`, `Tlong`, or `Tfloat`.
Consequently:

- a call in the C RHS executes before the fused store and leaves a primitive
  result temporary;
- primitive place reads and arithmetic capture only Copy scalar data (normally
  by shared borrow, with the body performing the read);
- an `Emoveplace` accepted at a primitive target has a primitive type and does
  not carry user-defined Rust `Drop` behavior;
- C/Rustlight has no expression form for Rust `drop(token)` or an owned
  destructor-bearing closure capture in this branch.

`tests/fused_capture/rhs_call.c` is translated by the real compiler and checks
that the call precedes `store_at_with`, the fused path is actually selected,
and C/default/fused output agrees.  We found no compiler-generated instance of
the API counterexample in the supported Rustlight RHS class.

This conclusion is deliberately narrower than “primitive target implies safe
capture.”  `is_primitive_scalar_type target_ty` alone would be insufficient in
a richer expression language.  Safety currently also depends on SimplExpr
call extraction, Rustlight RHS typing, and the absence of destructor-bearing
Rust expressions.

## 3. Actual printer eligibility

| Branch/condition | Implementation | What it establishes | Remaining gap |
|---|---|---|---|
| stable local base | `is_runtime_stable_local_ptr_place` | local Runtime `Tslice`; excludes native readonly and cast-tainted locals | not a general provenance proof |
| delta | `stable_fused_delta` | integer literal or local integer | purity follows from this small syntax, not a typed theorem |
| pointer shape | `fused_pointer_parts` | one `Oadd`/`Osub` layer | derived chains/complex bases fall back |
| direct Oadd load | dedicated load branch | preserves legacy `as usize` then access check | 64-bit target assumed by Coq model |
| derived load | `load_at` | checked signed derivation then common access | clone/keepalive silence remains assumed |
| store result | `is_primitive_scalar_type target_ty` | stored `T` is primitive Copy | alone does not prove capture silence |
| RHS order | `store_at_with(delta, || rhs)` | body after offset, before final access check | capture precedes offset |
| cast/complex/escape | structured non-match and taint checks | established cases use old path | no theorem that all Rustlight terms are classified correctly |

A suitable judgment is:

```text
EligibleFusedStore(base, delta, rhs, T, owner) iff
  StableRuntimeLocal(base)
  and PureStableDelta(delta)
  and ImmediateDerivedAccess
  and NoPointerCastOrEscape
  and PrimitiveCopy(T)
  and CaptureSilent(rhs)
  and WellFormedOwner(owner).
```

For the current grammar, `CaptureSilent(rhs)` is supported by a structural
argument: calls have been extracted and the remaining primitive expression
cannot own a destructor-bearing value.  P0-3J subsequently encoded this as the
explicit OCaml `is_capture_silent_rhs` decision and added an actual-Rustlight
Coq checker.  The two implementations are not proved extensionally equal.  If
Rustlight later gains call, block, aggregate-move, or destructor-bearing
expression forms, those forms must conservatively fail this decision or first
materialize the RHS without changing offset-failure ordering.

## 4. Non-trivial Coq model

`proofs/fused_access/FusedCaptureSemantics.v` defines old and fused executions
separately.  The fused execution performs `CaptureC` before `CheckOffsetC`; on
offset rejection it runs an explicit captured-value drop effect.  The trace
retains `DropC` and `PanicC`.  Only the internal `CaptureC` marker is hidden by
the observation projection.

The model proves:

- `observable_capture_breaks_offset_failure_refinement`: a capture that changes
  state/emits `DropC` is a checked counterexample to unrestricted refinement;
- `capture_silent_store_refinement`: if capture and rejection-time destruction
  both leave state unchanged, emit no observable event, and cannot panic, old
  and fused projected traces/results agree for success, RHS panic, final access
  rejection, and offset rejection;
- `eligible_capture_store_refinement`: a structured eligibility record implies
  refinement, and its `capture_silent` premise is used in the proof rather than
  being documentary.

The module compiles with Coq 8.12, passes `coqchk`, contains no `Admitted`,
`Axiom`, `Conjecture`, or core `Parameter`, and all three `Print Assumptions`
queries report `Closed under the global context`.

## 5. What remains outside the proof

The new theorem is still abstract-model-only.  It does not prove:

- Rust's closure capture inference or unwind/drop elaboration;
- that every OCaml printer match satisfies `CaptureSilent`;
- correspondence of `PtrOwner`, `Rc`, `RefCell`, raw pointer validity, or panic
  payloads to the model;
- Clight/Rustlight expression evaluation against the event semantics;
- end-to-end translation correctness.

It improves the prior result in one specific way: the model can now refute an
unsafe unrestricted rewrite, and the sufficient capture condition is a
logically necessary, used premise.  It does not verify the real optimizer.

## 6. Impact

The counterexample does not invalidate the historical benchmark results: the
real generated artifacts use primitive RHS temporaries/expressions, all fused
integration tests pass, and no tested generated closure moves a Drop-bearing
value.  It does limit generalization of those results to future Rustlight
expression forms.

No Runtime repair is warranted from current evidence.  P0-3J added the
structural printer authorization and the conditional actual-AST proof; the
remaining high-value obligation is the Rustlight-to-Rust closure-elaboration
correspondence, not further abstract Runtime equalities.
