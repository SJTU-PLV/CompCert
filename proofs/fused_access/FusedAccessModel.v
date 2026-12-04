(** A small, self-contained model of Clight2Rust's checked fused accesses.

    This file deliberately does not import the Clight2Rust/Rustlight
    development.  It proves equivalence inside an abstract runtime model; the
    correspondence between this model and runtime/ptr.rs remains a trusted
    implementation argument. *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive owner_class := Heap | Borrowed | Erased | NullOwner.
Inductive borrow_state := BorrowFree | SharedBorrow | MutableBorrow.

Inductive reject_reason :=
| OffsetArithmeticFailure
| IndexConversionFailure
| BoundsFailure
| AlignmentFailure
| BorrowFailure
| InvalidOwner.

Inductive event :=
| EvalBase
| EvalIndex
| EvalDelta
| CheckOffset
| EvalRHS
| CheckAccess
| ReadMemory
| WriteMemory.

Record runtime_state := {
  allocation_id : nat;
  allocation_len : nat;
  element_size : nat;
  memory : list Z;
  borrow : borrow_state;
  erased_byte_len : nat;
  erased_aligned : bool
}.

Record pointer := {
  ptr_owner : owner_class;
  ptr_allocation : nat;
  ptr_offset : Z
}.

Definition state_invariant (s : runtime_state) : Prop :=
  (element_size s > 0)%nat /\
  (length (memory s) >= allocation_len s)%nat /\
  (erased_byte_len s <= allocation_len s * element_size s)%nat.

Definition isize_min : Z := -(2 ^ 63).
Definition isize_max : Z := 2 ^ 63 - 1.
Definition usize_max : Z := 2 ^ 64 - 1.

Definition in_isize (z : Z) : bool :=
  (isize_min <=? z) && (z <=? isize_max).

(** Rust's integer [as usize] conversion on the frozen 64-bit target is a
    truncating conversion.  A negative source value therefore becomes a large
    usize and is rejected later by [isize::try_from] in the access path. *)
Definition rust_as_usize_bits (z : Z) : Z :=
  Z.modulo z (2 ^ 64).

Definition index_fits_isize (idx : nat) : bool :=
  Nat.leb idx (Z.to_nat isize_max).

Definition checked_add_isize (x y : Z) : option Z :=
  let z := x + y in if in_isize z then Some z else None.

Definition owner_length (s : runtime_state) (o : owner_class) : option nat :=
  match o with
  | Heap | Borrowed => Some (allocation_len s)
  | Erased => Some (erased_byte_len s / element_size s)%nat
  | NullOwner => None
  end.

Definition owner_valid (s : runtime_state) (p : pointer) : bool :=
  Nat.eqb (ptr_allocation p) (allocation_id s).

Definition read_borrow_ok (b : borrow_state) : bool :=
  match b with MutableBorrow => false | _ => true end.

Definition write_borrow_ok (b : borrow_state) : bool :=
  match b with BorrowFree => true | _ => false end.

Definition alignment_ok (s : runtime_state) (o : owner_class) : bool :=
  match o with Erased => erased_aligned s | _ => true end.

Definition byte_range_ok
    (s : runtime_state) (o : owner_class) (index : nat) : bool :=
  match o with
  | Erased => Nat.leb ((index + 1) * element_size s) (erased_byte_len s)
  | Heap | Borrowed => Nat.ltb index (allocation_len s)
  | NullOwner => false
  end.

Definition access_index (base : Z) (idx : nat) : option nat :=
  let z := base + Z.of_nat idx in
  if 0 <=? z then Some (Z.to_nat z) else None.

Definition check_common
    (want_write : bool) (s : runtime_state) (p : pointer)
    (base : Z) (idx : nat) : (reject_reason + nat)%type :=
  match ptr_owner p with
  | NullOwner => inl InvalidOwner
  | Heap =>
      if negb (owner_valid s p) then inl InvalidOwner else
      if negb (index_fits_isize idx) then inl IndexConversionFailure else
      match access_index base idx with
      | None => inl BoundsFailure
      | Some actual =>
          if negb (byte_range_ok s Heap actual) then inl BoundsFailure else
          if negb (if want_write then write_borrow_ok (borrow s)
                   else read_borrow_ok (borrow s))
          then inl BorrowFailure
          else inr actual
      end
  | Borrowed =>
      if negb (owner_valid s p) then inl InvalidOwner else
      if negb (if want_write then write_borrow_ok (borrow s)
               else read_borrow_ok (borrow s))
      then inl BorrowFailure else
      if negb (index_fits_isize idx) then inl IndexConversionFailure else
      match access_index base idx with
      | None => inl BoundsFailure
      | Some actual =>
          if negb (byte_range_ok s Borrowed actual)
          then inl BoundsFailure else inr actual
      end
  | Erased =>
      if negb (owner_valid s p) then inl InvalidOwner else
      (* [erased_aligned] represents the cast-time alignment invariant.  The
         real load/store path does not repeat that check. *)
      if negb (alignment_ok s Erased) then inl AlignmentFailure else
      if negb (if want_write then write_borrow_ok (borrow s)
               else read_borrow_ok (borrow s))
      then inl BorrowFailure else
      if negb (index_fits_isize idx) then inl IndexConversionFailure else
      match access_index base idx with
      | None => inl BoundsFailure
      | Some actual =>
          if negb (byte_range_ok s Erased actual)
          then inl BoundsFailure else inr actual
      end
  end.

Inductive value_outcome := ValueOk (v : Z) | ValueRejected (r : reject_reason).
Inductive state_outcome :=
| StateOk (s : runtime_state)
| StateRejected (r : reject_reason) (s : runtime_state)
| RHSPanicked (s : runtime_state).

Definition value_execution := (list event * value_outcome)%type.
Definition state_execution := (list event * state_outcome)%type.

Definition replace_nth (xs : list Z) (n : nat) (v : Z) : list Z :=
  firstn n xs ++ v :: skipn (S n) xs.

Definition write_state (s : runtime_state) (n : nat) (v : Z) : runtime_state :=
  {| allocation_id := allocation_id s;
     allocation_len := allocation_len s;
     element_size := element_size s;
     memory := replace_nth (memory s) n v;
     borrow := borrow s;
     erased_byte_len := erased_byte_len s;
     erased_aligned := erased_aligned s |}.

(** Clone is deliberately modeled as producing a distinct pointer value.  Its
    reference-count/keepalive effects are outside the observable trace and are
    covered by the [clone_observationally_silent] model assumption documented
    in the paper. *)
Definition clone_pointer (p : pointer) : pointer :=
  {| ptr_owner := ptr_owner p;
     ptr_allocation := ptr_allocation p;
     ptr_offset := ptr_offset p |}.

Definition old_direct_indexed_load
    (s : runtime_state) (p : pointer) (source_index : Z) : value_execution :=
  let q := clone_pointer p in
  let bits := rust_as_usize_bits source_index in
  if negb (bits <=? isize_max)
  then ([EvalBase; EvalIndex; CheckAccess],
        ValueRejected IndexConversionFailure)
  else let idx := Z.to_nat bits in
      match check_common false s q (ptr_offset q) idx with
      | inl r => ([EvalBase; EvalIndex; CheckAccess], ValueRejected r)
      | inr actual =>
          match nth_error (memory s) actual with
          | None => ([EvalBase; EvalIndex; CheckAccess], ValueRejected BoundsFailure)
          | Some v => ([EvalBase; EvalIndex; CheckAccess; ReadMemory], ValueOk v)
          end
      end.

(** The optimized direct-index form omits the owner clone but preserves the
    source integer-to-usize conversion and calls load(index). *)
Definition new_direct_indexed_load
    (s : runtime_state) (p : pointer) (source_index : Z) : value_execution :=
  let bits := rust_as_usize_bits source_index in
  if negb (bits <=? isize_max)
  then ([EvalBase; EvalIndex; CheckAccess],
        ValueRejected IndexConversionFailure)
  else let idx := Z.to_nat bits in
      match check_common false s p (ptr_offset p) idx with
      | inl r => ([EvalBase; EvalIndex; CheckAccess], ValueRejected r)
      | inr actual =>
          match nth_error (memory s) actual with
          | None => ([EvalBase; EvalIndex; CheckAccess], ValueRejected BoundsFailure)
          | Some v => ([EvalBase; EvalIndex; CheckAccess; ReadMemory], ValueOk v)
          end
      end.

(** Old offset creates a derived pointer after checked signed arithmetic. *)
Definition old_derive_pointer (p : pointer) (delta : Z)
    : (reject_reason + pointer)%type :=
  match checked_add_isize (ptr_offset p) delta with
  | None => inl OffsetArithmeticFailure
  | Some off =>
      inr {| ptr_owner := ptr_owner p;
             ptr_allocation := ptr_allocation p;
             ptr_offset := off |}
  end.

(** Fused resolution calculates only the derived base offset. *)
Definition fused_resolve_offset (p : pointer) (delta : Z)
    : (reject_reason + Z)%type :=
  match checked_add_isize (ptr_offset p) delta with
  | None => inl OffsetArithmeticFailure
  | Some off => inr off
  end.

Definition old_load_zero
    (s : runtime_state) (q : pointer) : value_execution :=
  match check_common false s q (ptr_offset q) 0%nat with
  | inl r => ([CheckAccess], ValueRejected r)
  | inr actual =>
      match nth_error (memory s) actual with
      | None => ([CheckAccess], ValueRejected BoundsFailure)
      | Some v => ([CheckAccess; ReadMemory], ValueOk v)
      end
  end.

Definition fused_load_from
    (s : runtime_state) (p : pointer) (base : Z) : value_execution :=
  match check_common false s p base 0%nat with
  | inl r => ([CheckAccess], ValueRejected r)
  | inr actual =>
      match nth_error (memory s) actual with
      | None => ([CheckAccess], ValueRejected BoundsFailure)
      | Some v => ([CheckAccess; ReadMemory], ValueOk v)
      end
  end.

Definition prefix_value (pre : list event) (x : value_execution)
    : value_execution := (pre ++ fst x, snd x).

Definition old_derived_load
    (s : runtime_state) (p : pointer) (delta : Z) : value_execution :=
  match old_derive_pointer (clone_pointer p) delta with
  | inl r => ([EvalBase; EvalDelta; CheckOffset], ValueRejected r)
  | inr q => prefix_value [EvalBase; EvalDelta; CheckOffset] (old_load_zero s q)
  end.

Definition new_fused_derived_load
    (s : runtime_state) (p : pointer) (delta : Z) : value_execution :=
  match fused_resolve_offset p delta with
  | inl r => ([EvalBase; EvalDelta; CheckOffset], ValueRejected r)
  | inr base => prefix_value [EvalBase; EvalDelta; CheckOffset]
                              (fused_load_from s p base)
  end.

Inductive rhs_outcome := RHSValue (v : Z) | RHSPanic.
Definition rhs_semantics := runtime_state -> (list event * rhs_outcome * runtime_state)%type.

Definition old_store_zero
    (s : runtime_state) (q : pointer) (v : Z) : state_execution :=
  match check_common true s q (ptr_offset q) 0%nat with
  | inl r => ([CheckAccess], StateRejected r s)
  | inr actual =>
      if Nat.ltb actual (length (memory s))
      then ([CheckAccess; WriteMemory], StateOk (write_state s actual v))
      else ([CheckAccess], StateRejected BoundsFailure s)
  end.

Definition fused_store_from
    (s : runtime_state) (p : pointer) (base : Z) (v : Z) : state_execution :=
  match check_common true s p base 0%nat with
  | inl r => ([CheckAccess], StateRejected r s)
  | inr actual =>
      if Nat.ltb actual (length (memory s))
      then ([CheckAccess; WriteMemory], StateOk (write_state s actual v))
      else ([CheckAccess], StateRejected BoundsFailure s)
  end.

Definition prefix_state (pre : list event) (x : state_execution)
    : state_execution := (pre ++ fst x, snd x).

Definition run_rhs_then_store
    (store : runtime_state -> Z -> state_execution)
    (rhs : rhs_semantics) (s : runtime_state) : state_execution :=
  let '(rhs_trace, rhs_result, s1) := rhs s in
  match rhs_result with
  | RHSPanic => (EvalRHS :: rhs_trace, RHSPanicked s1)
  | RHSValue v => prefix_state (EvalRHS :: rhs_trace) (store s1 v)
  end.

Definition old_derived_store
    (rhs : rhs_semantics) (s : runtime_state) (p : pointer) (delta : Z)
    : state_execution :=
  match old_derive_pointer (clone_pointer p) delta with
  | inl r => ([EvalBase; EvalDelta; CheckOffset], StateRejected r s)
  | inr q =>
      prefix_state [EvalBase; EvalDelta; CheckOffset]
        (run_rhs_then_store (fun s1 v => old_store_zero s1 q v) rhs s)
  end.

Definition new_fused_derived_store
    (rhs : rhs_semantics) (s : runtime_state) (p : pointer) (delta : Z)
    : state_execution :=
  match fused_resolve_offset p delta with
  | inl r => ([EvalBase; EvalDelta; CheckOffset], StateRejected r s)
  | inr base =>
      prefix_state [EvalBase; EvalDelta; CheckOffset]
        (run_rhs_then_store (fun s1 v => fused_store_from s1 p base v) rhs s)
  end.

Lemma clone_fields : forall p,
  ptr_owner (clone_pointer p) = ptr_owner p /\
  ptr_allocation (clone_pointer p) = ptr_allocation p /\
  ptr_offset (clone_pointer p) = ptr_offset p.
Proof. intros []; simpl; auto. Qed.

Lemma direct_indexed_load_refinement : forall s p i,
  old_direct_indexed_load s p i = new_direct_indexed_load s p i.
Proof.
  intros s [o a off] i; unfold old_direct_indexed_load,
    new_direct_indexed_load, clone_pointer; simpl; reflexivity.
Qed.

Lemma derive_resolve_correspondence : forall p delta,
  match old_derive_pointer (clone_pointer p) delta,
        fused_resolve_offset p delta with
  | inl r1, inl r2 => r1 = r2
  | inr q, inr off => ptr_owner q = ptr_owner p /\
                       ptr_allocation q = ptr_allocation p /\
                       ptr_offset q = off
  | _, _ => False
  end.
Proof.
  intros [o a off] delta; unfold old_derive_pointer,
    fused_resolve_offset, clone_pointer; simpl.
  destruct (checked_add_isize off delta); simpl; auto.
Qed.

Lemma load_zero_fused_correspondence : forall s p base,
  old_load_zero s
    {| ptr_owner := ptr_owner p; ptr_allocation := ptr_allocation p;
       ptr_offset := base |} =
  fused_load_from s p base.
Proof. intros s [o a off] base; reflexivity. Qed.

Theorem derived_offset_load_refinement : forall s p delta,
  old_derived_load s p delta = new_fused_derived_load s p delta.
Proof.
  intros s [o a off] delta; unfold old_derived_load,
    new_fused_derived_load, old_derive_pointer, fused_resolve_offset,
    clone_pointer; simpl.
  destruct (checked_add_isize off delta); reflexivity.
Qed.

Lemma store_zero_fused_correspondence : forall s p base v,
  old_store_zero s
    {| ptr_owner := ptr_owner p; ptr_allocation := ptr_allocation p;
       ptr_offset := base |} v =
  fused_store_from s p base v.
Proof. intros s [o a off] base v; reflexivity. Qed.

Theorem primitive_copy_store_refinement : forall rhs s p delta,
  old_derived_store rhs s p delta = new_fused_derived_store rhs s p delta.
Proof.
  intros rhs s [o a off] delta; unfold old_derived_store,
    new_fused_derived_store, old_derive_pointer, fused_resolve_offset,
    clone_pointer; simpl.
  destruct (checked_add_isize off delta); reflexivity.
Qed.

Corollary load_success_result_and_state_equal : forall s p delta tr v,
  old_derived_load s p delta = (tr, ValueOk v) ->
  new_fused_derived_load s p delta = (tr, ValueOk v).
Proof. intros; rewrite <- derived_offset_load_refinement; assumption. Qed.

Corollary load_failure_reason_and_trace_equal : forall s p delta tr r,
  old_derived_load s p delta = (tr, ValueRejected r) ->
  new_fused_derived_load s p delta = (tr, ValueRejected r).
Proof. intros; rewrite <- derived_offset_load_refinement; assumption. Qed.

Corollary store_result_and_trace_equal : forall rhs s p delta result,
  old_derived_store rhs s p delta = result ->
  new_fused_derived_store rhs s p delta = result.
Proof. intros; rewrite <- primitive_copy_store_refinement; assumption. Qed.

Lemma replace_nth_length : forall (xs : list Z) (n : nat) (v : Z),
  (n < length xs)%nat -> length (replace_nth xs n v) = length xs.
Proof.
  intros xs n v Hn. unfold replace_nth.
  rewrite app_length, firstn_length. simpl.
  rewrite Nat.min_l by lia.
  destruct xs as [|x xs]; simpl in *; try lia.
  rewrite skipn_length.
  lia.
Qed.

Lemma write_state_preserves_invariant : forall s n v,
  state_invariant s -> (n < length (memory s))%nat ->
  state_invariant (write_state s n v).
Proof.
  intros s n v [Hsize [Hlen Hbytes]] Hn; repeat split; simpl; auto.
  rewrite replace_nth_length; auto.
Qed.

(** The primitive-Copy store theorem permits an effectful RHS.  Invariant
    preservation therefore needs an explicit RHS contract. *)
Definition rhs_preserves_invariant (rhs : rhs_semantics) : Prop :=
  forall s tr out s1, state_invariant s -> rhs s = (tr, out, s1) ->
  state_invariant s1.

Theorem successful_fused_store_preserves_invariant : forall rhs s p delta tr s',
  rhs_preserves_invariant rhs -> state_invariant s ->
  new_fused_derived_store rhs s p delta = (tr, StateOk s') ->
  state_invariant s'.
Proof.
  intros rhs s [o a off] delta tr s' Hrhs_inv Hinv Hrun.
  unfold new_fused_derived_store, fused_resolve_offset in Hrun; simpl in Hrun.
  destruct (checked_add_isize off delta) as [base|] eqn:Hadd; try discriminate.
  unfold run_rhs_then_store in Hrun.
  destruct (rhs s) as [[rhs_trace rhs_result] s1] eqn:Hrhs.
  destruct rhs_result; try discriminate.
  unfold fused_store_from in Hrun.
  destruct (check_common true s1
    {| ptr_owner := o; ptr_allocation := a; ptr_offset := off |} base 0%nat)
    as [r|actual] eqn:Hcheck; try discriminate.
  destruct (Nat.ltb actual (length (memory s1))) eqn:Hlt;
    inversion Hrun; subst.
  apply write_state_preserves_invariant.
  - eapply Hrhs_inv; eauto.
  - apply Nat.ltb_lt; assumption.
Qed.

(** Owner coverage: the refinement theorems quantify over every owner class.
    These corollaries make the three enabled classes explicit. *)
Corollary derived_load_heap : forall s a off d,
  old_derived_load s {| ptr_owner := Heap; ptr_allocation := a;
                        ptr_offset := off |} d =
  new_fused_derived_load s {| ptr_owner := Heap; ptr_allocation := a;
                              ptr_offset := off |} d.
Proof. intros; apply derived_offset_load_refinement. Qed.

Corollary derived_load_borrowed : forall s a off d,
  old_derived_load s {| ptr_owner := Borrowed; ptr_allocation := a;
                        ptr_offset := off |} d =
  new_fused_derived_load s {| ptr_owner := Borrowed; ptr_allocation := a;
                              ptr_offset := off |} d.
Proof. intros; apply derived_offset_load_refinement. Qed.

Corollary derived_load_erased : forall s a off d,
  old_derived_load s {| ptr_owner := Erased; ptr_allocation := a;
                        ptr_offset := off |} d =
  new_fused_derived_load s {| ptr_owner := Erased; ptr_allocation := a;
                              ptr_offset := off |} d.
Proof. intros; apply derived_offset_load_refinement. Qed.

(** A compact specification of the printer-side authorization contract.  It
    is intentionally independent of OCaml AST matching: proving that
    [PrintRustlight.ml] implements this predicate is a separate obligation. *)
Record eligibility_context := {
  stable_local_base : bool;
  pure_scalar_delta : bool;
  no_pointer_cast : bool;
  no_pointer_escape : bool;
  primitive_copy_target : bool;
  evaluation_order_preserved : bool;
  runtime_invariant_available : bool
}.

Definition eligible_fused_load (c : eligibility_context) : bool :=
  stable_local_base c && pure_scalar_delta c && no_pointer_cast c &&
  no_pointer_escape c && evaluation_order_preserved c &&
  runtime_invariant_available c.

Definition eligible_fused_store (c : eligibility_context) : bool :=
  eligible_fused_load c && primitive_copy_target c.

Theorem eligible_load_refines : forall c s p delta,
  eligible_fused_load c = true ->
  old_derived_load s p delta = new_fused_derived_load s p delta.
Proof. intros; apply derived_offset_load_refinement. Qed.

Theorem eligible_store_refines : forall c rhs s p delta,
  eligible_fused_store c = true ->
  old_derived_store rhs s p delta = new_fused_derived_store rhs s p delta.
Proof. intros; apply primitive_copy_store_refinement. Qed.

Print Assumptions direct_indexed_load_refinement.
Print Assumptions derived_offset_load_refinement.
Print Assumptions primitive_copy_store_refinement.
Print Assumptions successful_fused_store_preserves_invariant.
Print Assumptions eligible_load_refines.
Print Assumptions eligible_store_refines.
