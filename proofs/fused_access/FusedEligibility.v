(** A checker over the actual Rustlight AST used by the fused-store printer.
    This file establishes syntactic/type facts.  Its final bridge theorem keeps
    Rust closure elaboration as an explicit correspondence obligation. *)

From Coq Require Import Bool List ZArith.
Require Import Integers Cop Rusttypes Rustlight FusedCaptureSemantics.

Definition primitive_scalarb (ty : Rusttypes.type) : bool :=
  match ty with
  | Tint _ _ | Tlong _ | Tfloat _ => true
  | _ => false
  end.

Fixpoint capture_silent_placeb (fuel : nat) (p : place) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match p with
      | Plocal _ _ => true
      | Pfield base _ _ | Pderef base _ | Pdowncast base _ _
      | ParrayIndex base _ _ => capture_silent_placeb n base
      | Pparenthesize _ _ pe => capture_silent_pexprb n pe
      | Ppair _ _ => false
      end
  end
with capture_silent_pexprb (fuel : nat) (pe : pexpr) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match pe with
      | Eunit | Eref _ _ _ _ => false
      | Econst_int _ _ | Econst_float _ _ | Econst_single _ _
      | Econst_long _ _ | Eglobal _ _ | Esizeof _ _ => true
      | Eplace p _ | Ecktag p _ => capture_silent_placeb n p
      | Eunop _ inner _ | Eas inner _ | Ederef inner _ =>
          capture_silent_pexprb n inner
      | Ebinop _ lhs rhs _ =>
          capture_silent_pexprb n lhs && capture_silent_pexprb n rhs
      end
  end.

Definition capture_silent_rhsb (fuel : nat) (target : Rusttypes.type)
    (e : expr) : bool :=
  primitive_scalarb target && primitive_scalarb (typeof e) &&
  match e with
  | Epure pe => capture_silent_pexprb fuel pe
  | Emoveplace _ _ => false
  end.

Theorem capture_silent_rhs_is_pure_primitive :
  forall fuel target e,
    capture_silent_rhsb fuel target e = true ->
    primitive_scalarb target = true /\
    primitive_scalarb (typeof e) = true /\
    exists pe, e = Epure pe /\ capture_silent_pexprb fuel pe = true.
Proof.
  intros fuel target [p ty|pe] H; unfold capture_silent_rhsb in H; simpl in H.
  - destruct (primitive_scalarb target), (primitive_scalarb ty); discriminate.
  - repeat rewrite andb_true_iff in H.
    destruct H as [[Ht He] Hp]. repeat split; auto. exists pe; auto.
Qed.

Theorem capture_silent_rhs_rejects_move :
  forall fuel target p ty,
    capture_silent_rhsb fuel target (Emoveplace p ty) = false.
Proof.
  intros; unfold capture_silent_rhsb; simpl.
  destruct (primitive_scalarb target), (primitive_scalarb ty); reflexivity.
Qed.

Definition sample_i32 := Tint Ctypes.I32 Ctypes.Signed.
Definition sample_local := Plocal 1%positive sample_i32.

Example primitive_literal_is_authorized :
  capture_silent_rhsb 2 sample_i32
    (Epure (Econst_int Int.zero sample_i32)) = true.
Proof. reflexivity. Qed.

Example primitive_arithmetic_is_authorized :
  capture_silent_rhsb 4 sample_i32
    (Epure (Ebinop Oadd (Eplace sample_local sample_i32)
             (Econst_int Int.one sample_i32) sample_i32)) = true.
Proof. reflexivity. Qed.

Example explicit_reference_is_rejected :
  capture_silent_rhsb 3 sample_i32
    (Epure (Eas (Eref 1%positive Mutable sample_local
                   (Treference 1%positive Mutable sample_i32)) sample_i32)) = false.
Proof. reflexivity. Qed.

Example aggregate_move_is_rejected :
  capture_silent_rhsb 3 sample_i32
    (Emoveplace (Plocal 2%positive (Tstruct nil 3%positive))
                (Tstruct nil 3%positive)) = false.
Proof. reflexivity. Qed.

(** This is the remaining Rust elaboration obligation.  It is intentionally a
    premise, rather than being hidden in the syntactic checker: Rustlight has
    no semantics for closure capture or Drop. *)
Definition rust_capture_elaboration_sound
    (fuel : nat) (target : Rusttypes.type) (e : expr)
    (capture drop : effect) : Prop :=
  capture_silent_rhsb fuel target e = true -> capture_silent capture drop.

Theorem rustlight_eligible_store_refines :
  forall fuel target e capture drop rhs s offset_ok access_ok value,
    capture_silent_rhsb fuel target e = true ->
    rust_capture_elaboration_sound fuel target e capture drop ->
    observe (fused_store offset_ok access_ok value capture drop rhs s) =
    observe (legacy_store offset_ok access_ok value rhs s).
Proof.
  intros fuel target e capture drop rhs s offset_ok access_ok value
    Helig Helaboration.
  apply capture_silent_store_refinement. apply Helaboration; assumption.
Qed.

Print Assumptions capture_silent_rhs_is_pure_primitive.
Print Assumptions capture_silent_rhs_rejects_move.
Print Assumptions rustlight_eligible_store_refines.
