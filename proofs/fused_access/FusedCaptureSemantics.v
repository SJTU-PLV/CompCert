(** A non-trivial model of the evaluation-order boundary introduced by
    [Ptr::store_at_with].  Unlike FusedAccessModel.v, this model makes closure
    construction observable and therefore admits counterexamples when capture
    is not silent. *)

From Coq Require Import List ZArith Bool.
Import ListNotations.

Inductive capture_event :=
| EvalBaseC | EvalDeltaC | CaptureC | CheckOffsetC | EvalRHSC
| CheckAccessC | WriteMemoryC | DropC | PanicC.

Record observable_state := {
  effect_counter : nat;
  stored_value : Z
}.

Inductive effect_outcome :=
| EffectOk (s : observable_state)
| EffectPanic (s : observable_state).

Definition effect := observable_state -> (list capture_event * effect_outcome).

Inductive store_outcome :=
| StoreOk (s : observable_state)
| StoreRejected (s : observable_state)
| StorePanicked (s : observable_state).

Definition execution := (list capture_event * store_outcome)%type.

Definition silent_effect : effect := fun s => ([], EffectOk s).

Definition capture_silent (capture drop : effect) : Prop :=
  (forall s, capture s = ([], EffectOk s)) /\
  (forall s, drop s = ([], EffectOk s)).

Definition run_rhs (rhs : effect) (s : observable_state)
    : (list capture_event * effect_outcome) := rhs s.

Definition finish_store (access_ok : bool) (value : Z)
    (s : observable_state) : execution :=
  if access_ok then
    ([CheckAccessC; WriteMemoryC],
     StoreOk {| effect_counter := effect_counter s; stored_value := value |})
  else ([CheckAccessC], StoreRejected s).

(** The legacy expression checks the derived offset before evaluating the
    RHS.  There is no closure construction step. *)
Definition legacy_store (offset_ok access_ok : bool) (value : Z)
    (rhs : effect) (s : observable_state) : execution :=
  if offset_ok then
    let '(tr, out) := run_rhs rhs s in
    match out with
    | EffectPanic s1 =>
        ([EvalBaseC; EvalDeltaC; CheckOffsetC; EvalRHSC] ++ tr ++ [PanicC],
         StorePanicked s1)
    | EffectOk s1 =>
        let '(tr2, out2) := finish_store access_ok value s1 in
        ([EvalBaseC; EvalDeltaC; CheckOffsetC; EvalRHSC] ++ tr ++ tr2, out2)
    end
  else ([EvalBaseC; EvalDeltaC; CheckOffsetC], StoreRejected s).

(** The fused expression constructs its closure before entering the method.
    On offset rejection the closure is destroyed while unwinding.  [drop]
    abstracts effects of destroying captured values in that path. *)
Definition fused_store (offset_ok access_ok : bool) (value : Z)
    (capture drop rhs : effect) (s : observable_state) : execution :=
  let '(capture_trace, captured) := capture s in
  match captured with
  | EffectPanic s1 =>
      ([EvalBaseC; EvalDeltaC; CaptureC] ++ capture_trace ++ [PanicC],
       StorePanicked s1)
  | EffectOk s1 =>
      if offset_ok then
        let '(rhs_trace, rhs_out) := run_rhs rhs s1 in
        match rhs_out with
        | EffectPanic s2 =>
            ([EvalBaseC; EvalDeltaC; CaptureC] ++ capture_trace ++
             [CheckOffsetC; EvalRHSC] ++ rhs_trace ++ [PanicC],
             StorePanicked s2)
        | EffectOk s2 =>
            let '(tr2, out2) := finish_store access_ok value s2 in
            ([EvalBaseC; EvalDeltaC; CaptureC] ++ capture_trace ++
             [CheckOffsetC; EvalRHSC] ++ rhs_trace ++ tr2, out2)
        end
      else
        let '(drop_trace, dropped) := drop s1 in
        match dropped with
        | EffectOk s2 =>
            ([EvalBaseC; EvalDeltaC; CaptureC] ++ capture_trace ++
             [CheckOffsetC] ++ drop_trace, StoreRejected s2)
        | EffectPanic s2 =>
            ([EvalBaseC; EvalDeltaC; CaptureC] ++ capture_trace ++
             [CheckOffsetC] ++ drop_trace ++ [PanicC], StorePanicked s2)
        end
  end.

(** Capture itself is an internal implementation event.  Effects emitted by
    capture or destruction, including [DropC] and [PanicC], remain visible. *)
Definition observable_event (e : capture_event) : bool :=
  match e with CaptureC => false | _ => true end.

Definition observe (x : execution) : execution :=
  (filter observable_event (fst x), snd x).

Theorem capture_silent_store_refinement :
  forall capture drop rhs s offset_ok access_ok value,
    capture_silent capture drop ->
    observe (fused_store offset_ok access_ok value capture drop rhs s) =
    observe (legacy_store offset_ok access_ok value rhs s).
Proof.
  intros capture drop rhs s offset_ok access_ok value [Hcapture Hdrop].
  unfold fused_store, observe, legacy_store, run_rhs.
  rewrite Hcapture. simpl.
  destruct offset_ok eqn:Hoffset; simpl.
  - destruct (rhs s) as [rhs_trace rhs_out] eqn:Hrhs; simpl.
    destruct rhs_out; simpl; rewrite ?filter_app; simpl; try reflexivity.
    destruct access_ok; simpl; rewrite ?filter_app; reflexivity.
  - rewrite Hdrop. reflexivity.
Qed.

(** An observable capture invalidates the unrestricted refinement claim. *)
Definition incrementing_capture : effect := fun s =>
  ([DropC],
   EffectOk {| effect_counter := S (effect_counter s);
               stored_value := stored_value s |}).

Definition sample_observable_state : observable_state :=
  {| effect_counter := 0; stored_value := 7 |}.

Example observable_capture_breaks_offset_failure_refinement :
  observe (fused_store false true 9 incrementing_capture silent_effect
            silent_effect sample_observable_state) <>
  observe (legacy_store false true 9 silent_effect sample_observable_state).
Proof. discriminate. Qed.

(** Eligibility is not decorative: capture silence is a premise used by the
    refinement theorem, in addition to the structural printer conditions. *)
Record store_eligibility := {
  stable_base : Prop;
  pure_delta : Prop;
  primitive_copy_result : Prop;
  capture_is_silent : Prop
}.

Definition EligibleFusedStore (e : store_eligibility)
    (capture drop : effect) : Prop :=
  stable_base e /\ pure_delta e /\ primitive_copy_result e /\
  capture_is_silent e /\ capture_silent capture drop.

Theorem eligible_capture_store_refinement :
  forall eligibility capture drop rhs s offset_ok access_ok value,
    EligibleFusedStore eligibility capture drop ->
    observe (fused_store offset_ok access_ok value capture drop rhs s) =
    observe (legacy_store offset_ok access_ok value rhs s).
Proof.
  intros eligibility capture drop rhs s offset_ok access_ok value
    [_ [_ [_ [_ Hsilent]]]].
  now apply capture_silent_store_refinement.
Qed.

Print Assumptions capture_silent_store_refinement.
Print Assumptions observable_capture_breaks_offset_failure_refinement.
Print Assumptions eligible_capture_store_refinement.
