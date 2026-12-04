From Coq Require Import ZArith List.
Require Import FusedAccessModel.
Import ListNotations.
Open Scope Z_scope.

Definition sample_state : runtime_state :=
  {| allocation_id := 7%nat;
     allocation_len := 4%nat;
     element_size := 1%nat;
     memory := [10; 20; 30; 40];
     borrow := BorrowFree;
     erased_byte_len := 4%nat;
     erased_aligned := true |}.

Definition heap_at_two : pointer :=
  {| ptr_owner := Heap; ptr_allocation := 7%nat; ptr_offset := 2 |}.

Example negative_offset_inside_allocation :
  new_fused_derived_load sample_state heap_at_two (-1) =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess; ReadMemory], ValueOk 20).
Proof. reflexivity. Qed.

Definition max_pointer : pointer :=
  {| ptr_owner := Heap; ptr_allocation := 7%nat; ptr_offset := isize_max |}.

Example signed_offset_overflow_rejected_before_access :
  new_fused_derived_load sample_state max_pointer 1 =
  ([EvalBase; EvalDelta; CheckOffset],
   ValueRejected OffsetArithmeticFailure).
Proof. reflexivity. Qed.

Definition heap_one_past : pointer :=
  {| ptr_owner := Heap; ptr_allocation := 7%nat; ptr_offset := 4 |}.

Example one_past_dereference_rejected :
  new_fused_derived_load sample_state heap_one_past 0 =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess],
   ValueRejected BoundsFailure).
Proof. reflexivity. Qed.

Definition null_pointer : pointer :=
  {| ptr_owner := NullOwner; ptr_allocation := 7%nat; ptr_offset := 0 |}.

Example null_load_rejected :
  new_fused_derived_load sample_state null_pointer 0 =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess],
   ValueRejected InvalidOwner).
Proof. reflexivity. Qed.

Definition short_erased_state : runtime_state :=
  {| allocation_id := 7%nat;
     allocation_len := 2%nat;
     element_size := 2%nat;
     memory := [10; 20];
     borrow := BorrowFree;
     erased_byte_len := 1%nat;
     erased_aligned := true |}.

Definition erased_zero : pointer :=
  {| ptr_owner := Erased; ptr_allocation := 7%nat; ptr_offset := 0 |}.

Example erased_byte_range_rejected :
  new_fused_derived_load short_erased_state erased_zero 0 =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess],
   ValueRejected BoundsFailure).
Proof. reflexivity. Qed.

Definition unaligned_erased_state : runtime_state :=
  {| allocation_id := 7%nat;
     allocation_len := 2%nat;
     element_size := 1%nat;
     memory := [10; 20];
     borrow := BorrowFree;
     erased_byte_len := 2%nat;
     erased_aligned := false |}.

Example erased_alignment_rejected :
  new_fused_derived_load unaligned_erased_state erased_zero 0 =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess],
   ValueRejected AlignmentFailure).
Proof. reflexivity. Qed.

Definition mutably_borrowed_state : runtime_state :=
  {| allocation_id := 7%nat;
     allocation_len := 4%nat;
     element_size := 1%nat;
     memory := [10; 20; 30; 40];
     borrow := MutableBorrow;
     erased_byte_len := 4%nat;
     erased_aligned := true |}.

Example read_borrow_conflict_rejected :
  new_fused_derived_load mutably_borrowed_state heap_at_two 0 =
  ([EvalBase; EvalDelta; CheckOffset; CheckAccess],
   ValueRejected BorrowFailure).
Proof. reflexivity. Qed.

Example unsigned_index_conversion_rejected :
  new_direct_indexed_load sample_state heap_at_two (-1) =
  ([EvalBase; EvalIndex; CheckAccess], ValueRejected IndexConversionFailure).
Proof. reflexivity. Qed.

Definition rhs_panic : rhs_semantics :=
  fun s => ([WriteMemory], RHSPanic, s).

Example rhs_panic_preserves_order :
  new_fused_derived_store rhs_panic sample_state heap_at_two 0 =
  ([EvalBase; EvalDelta; CheckOffset; EvalRHS; WriteMemory],
   RHSPanicked sample_state).
Proof. reflexivity. Qed.

Definition rhs_value (v : Z) : rhs_semantics :=
  fun s => ([], RHSValue v, s).

Example offset_failure_prevents_rhs :
  new_fused_derived_store (rhs_value 99) sample_state max_pointer 1 =
  ([EvalBase; EvalDelta; CheckOffset],
   StateRejected OffsetArithmeticFailure sample_state).
Proof. reflexivity. Qed.

Definition shared_state : runtime_state :=
  {| allocation_id := 7%nat;
     allocation_len := 4%nat;
     element_size := 1%nat;
     memory := [10; 20; 30; 40];
     borrow := SharedBorrow;
     erased_byte_len := 4%nat;
     erased_aligned := true |}.

Definition rhs_changes_first : rhs_semantics :=
  fun s => ([WriteMemory], RHSValue 99, write_state s 0%nat 77).

Example rhs_runs_before_final_borrow_failure :
  new_fused_derived_store rhs_changes_first shared_state heap_at_two 0 =
  ([EvalBase; EvalDelta; CheckOffset; EvalRHS; WriteMemory; CheckAccess],
   StateRejected BorrowFailure (write_state shared_state 0%nat 77)).
Proof. reflexivity. Qed.

Example old_and_new_share_negative_case :
  old_derived_store rhs_changes_first shared_state heap_at_two 0 =
  new_fused_derived_store rhs_changes_first shared_state heap_at_two 0.
Proof. apply primitive_copy_store_refinement. Qed.

Print Assumptions negative_offset_inside_allocation.
Print Assumptions offset_failure_prevents_rhs.
Print Assumptions rhs_runs_before_final_borrow_failure.
