(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * I3bL1.RtEntry — the fast call a dynamic block's TABLE step makes (              ,           ;        I3b
      link 1). PROPOSAL for I3bRtW r2, not frozen.

    inflate.c's TABLE falls through LENLENS, CODELENS, LEN_ and LEN in one trip of the for loop (no break), and
    the model does the same: [inf_TABLE14] calls [inf_LENLENS14], which calls [inf_CODELENS14], whose success arm ends
    [inf_LEN_14 (qmode q3 M_LEN_)]. So in a one-shot run the first LEN trip of every dynamic block, fast call
    included, runs inside the step from the TABLE state, where [rt_fast_args] is [None].
    [rt_dyn_entry c q] names the LEN_ state that step enters, without copying the model: under flush Z_TREES the
    same CODELENS tail leaves at it ([InfLeave (qmode q3 M_LEN_)], inflate.c's Z_TREES return at LEN_).
    [rt_dyn_entry_step]: that is the state the real step (flush not Z_TREES) hands to [inf_LEN_14]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition ctx_trees (c : InfCtx) : InfCtx := mkInfCtx Z_TREES (n_walloc c) (n_wfresh c).

Definition rt_dyn_entry (c : InfCtx) (q : InfSt) : option InfSt :=
  match q_mode q with
  | M_TABLE | M_LENLENS | M_CODELENS =>
      match inf_step14 (ctx_trees c) q with
      | InfLeave qx => match q_mode qx with M_LEN_ => Some qx | _ => None end
      | _ => None
      end
  | _ => None
  end.

End RtBudS.
Ltac dsplit :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x eqn:?
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma cl_trees : forall c q qx, n_flush c <> Z_TREES -> q_mode q = M_CODELENS ->
  inf_CODELENS14 (ctx_trees c) q = InfLeave qx -> q_mode qx = M_LEN_ -> inf_CODELENS14 c q = inf_LEN_14 qx.
Proof.
  intros c q qx HF Hm H Hq. revert H.
  unfold inf_CODELENS14. cbv zeta. cbn [n_flush ctx_trees].
  change (Z.eqb Z_TREES Z_TREES) with true.
  destruct (Z.eqb_spec (n_flush c) Z_TREES) as [E|_]; [contradiction|].
  dsplit; intro H; try discriminate H; injection H as <-; try reflexivity;
    unfold q_mode in Hq, Hm; cbn in Hq; rewrite Hm in Hq; discriminate Hq.
Qed.

Lemma ll_trees : forall c q qx, n_flush c <> Z_TREES -> q_mode q = M_LENLENS ->
  inf_LENLENS14 (ctx_trees c) q = InfLeave qx -> q_mode qx = M_LEN_ -> inf_LENLENS14 c q = inf_LEN_14 qx.
Proof.
  intros c q qx HF Hm H Hq. revert H.
  unfold inf_LENLENS14. cbv zeta.
  dsplit; intro H; try discriminate H;
    try (injection H as <-; unfold q_mode in Hq, Hm; cbn in Hq; rewrite Hm in Hq; discriminate Hq);
    refine (cl_trees c _ qx HF _ H Hq); reflexivity.
Qed.

Lemma tb_trees : forall c q qx, n_flush c <> Z_TREES -> q_mode q = M_TABLE ->
  inf_TABLE14 (ctx_trees c) q = InfLeave qx -> q_mode qx = M_LEN_ -> inf_TABLE14 c q = inf_LEN_14 qx.
Proof.
  intros c q qx HF Hm H Hq. revert H.
  unfold inf_TABLE14. cbv zeta.
  dsplit; intro H; try discriminate H;
    try (injection H as <-; unfold q_mode in Hq, Hm; cbn in Hq; rewrite Hm in Hq; discriminate Hq);
    refine (ll_trees c _ qx HF _ H Hq); reflexivity.
Qed.

Lemma rt_dyn_entry_step : forall c q qx, n_flush c <> Z_TREES ->
  rt_dyn_entry c q = Some qx -> inf_step14 c q = inf_LEN_14 qx.
Proof.
  intros c q qx HF H. unfold rt_dyn_entry in H.
  destruct (q_mode q) eqn:Em; try discriminate H;
    destruct (inf_step14 (ctx_trees c) q) as [x|x|x r|x|] eqn:ES; try discriminate H;
    destruct (q_mode x) eqn:Ex; try discriminate H; injection H as <-;
    unfold inf_step14 in ES |- *; rewrite Em in ES |- *.
  - exact (tb_trees c q x HF Em ES Ex).
  - exact (ll_trees c q x HF Em ES Ex).
  - exact (cl_trees c q x HF Em ES Ex).
Qed.

(** The proposed r2 fact: r1's two clauses, and the fast call a TABLE step's fall-through makes, appended last. *)
Definition RtDistW2 (W : Z) (c : InfCtx) (q0 : InfSt) : Prop :=
  forall k q, inf_iter14 k c q0 = Some q ->
    u_offset (s_cur (q_st q)) <= W
    /\ (forall a, rt_fast_args q = Some a -> FastW W a)
    /\ (forall qx a, rt_dyn_entry c q = Some qx -> rt_fast_args qx = Some a -> FastW W a).

Lemma RtDistW2_r1 : forall W c q0, RtDistW2 W c q0 -> RtDistW W c q0.
Proof.
  intros W c q0 H k q E. destruct (H k q E) as (A & B & _). split; [exact A | exact B].
Qed.

End RtBudS.
