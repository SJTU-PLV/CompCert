# Fused checked access proof prototype

Build with the project switch:

```sh
opam exec --switch=rcompcerto -- make
```

`FusedAccessModel.v` is deliberately standalone. It proves equivalence between
separately defined legacy and fused abstract executions. It does not verify the
Rust implementation in `runtime/ptr.rs`; see
`paper/scp/scp-fused-access-proof.md` for the correspondence assumptions.

`FusedCaptureSemantics.v` makes closure construction observable.  It contains
an executable counterexample to unrestricted store fusion and proves projected
trace/result refinement only under an explicitly used `capture_silent`
condition.  This remains an abstract result, not a semantics for Rust closure
lowering or unwinding.

`FusedEligibility.v` imports the real Rustlight AST.  Its executable checker
rejects moves, explicit references, non-primitive results, and unsupported
places; its bridge theorem keeps Rust closure elaboration as an explicit proof
obligation rather than equating syntactic acceptance with Rust semantics.
