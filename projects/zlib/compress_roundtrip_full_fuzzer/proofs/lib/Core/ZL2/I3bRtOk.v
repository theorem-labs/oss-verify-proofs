(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bRtOk — RT's successful call, read at the states its loop reaches (pc-inflate,           ;        I3b
      link 2). NEW.

    When RT's loop leaves with Z_STREAM_END:
    - [iter_suffix]: from every state its trips reach, the loop still leaves the same way;
    - [cont_not_bad] / [step_not_fuel]: no trip from a reached state ends at BAD or runs out of fuel;
    - [fast_ok_of_LEN]: a fast call that ends a trip well (InfCont, not BAD) ended its loop at a guard stop or an end
      of block (InflateFast's IfStop / IfEob), never IfBad / IfFuel / IfCont;
    - [tb_conv] (with [ll_conv], [cl_conv]): a TABLE trip that ends well under any flush but Z_TREES leaves at LEN_
      under Z_TREES (the converse of               's I3bL1/RtEntry.tb_trees); [dyn_entry_of_table]: so
      [rt_dyn_entry] names that LEN_ state. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.InflateFast Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IFastKit Core.BridgeW.Infl.IFast Core.BridgeW.Infl.ILoop Core.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtEntry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** The loop from a reached state *)

Lemma iter_suffix : forall j k c q q' qf, Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (Core.Spec.PngModel.Inflate.InfLeave qf) ->
  Core.Spec.PngModel.Inflate14.inf_iter14 j c q = Some q' -> exists k', Core.Spec.PngModel.Inflate14.inf_loop14 k' c q'
    = Some (Core.Spec.PngModel.Inflate.InfLeave qf).
Proof.
  induction j as [|j IH]; intros k c q q' qf Hl Hi.
  - injection Hi as <-. exists k. exact Hl.
  - cbn [Core.Spec.PngModel.Inflate14.inf_iter14] in Hi.
    destruct (Core.Spec.PngModel.Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; try discriminate Hi.
    destruct k as [|k]; [discriminate Hl|]. rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hl.
    exact (IH k c q1 q' qf Hl Hi).
Qed.

Lemma cont_not_bad : forall k c q qf, Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (Core.Spec.PngModel.Inflate.InfLeave qf) ->
  Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  forall q1, Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate.InfCont q1 ->
    Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD.
Proof.
  intros [|k] c q qf Hl Hret q1 Hs Hb; [discriminate Hl|].
  rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, Hs in Hl.
  assert (Eb : is_bad q1 = true) by (unfold is_bad; rewrite Hb; reflexivity).
  destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
  rewrite Hret in Hr. discriminate Hr.
Qed.

Lemma step_not_fuel : forall k c q qf, Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (Core.Spec.PngModel.Inflate.InfLeave qf) -> Core.Spec.PngModel.Inflate14.inf_step14 c q <>
  Core.Spec.PngModel.Inflate.InfFuel.
Proof.
  intros [|k] c q qf Hl E; [discriminate Hl|]. rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, E in Hl. discriminate
    Hl.
Qed.

(** ** The fast call of a trip that ends well *)

Lemma fast_ok_of_LEN : forall q q1, 6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br q) -> 258 <=
  Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob q) ->
  ZBitsIn.br_bits (Core.Spec.PngModel.Inflate.q_br q) < 8 ->   (* [14] zlib 1.4's fast path also asks bits < 8 *)
  Core.Spec.PngModel.Inflate14.inf_LEN14 q = Core.Spec.PngModel.Inflate.InfCont q1 -> Core.Spec.PngModel.Inflate.q_mode
    q1 <> Core.Spec.PngModel.Inflate.M_BAD ->
  exists r, Core.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (Core.Spec.PngModel.InflateFast.f_end
    (Core.Spec.PngModel.InflateFast.if_ctx (fast_args q)) - Core.Spec.PngModel.InflateFast.f_out
    (Core.Spec.PngModel.InflateFast.if_st0 (fast_args q)))))
              (Core.Spec.PngModel.InflateFast.if_ctx (fast_args q)) (Core.Spec.PngModel.InflateFast.if_st0 (fast_args
                q)) = Some r
    /\ match r with Core.Spec.PngModel.InflateFast.IfStop _ | Core.Spec.PngModel.InflateFast.IfEob _ => True | _ =>
      False end.
Proof.
  intros q q1 H6 H258 Hb8 E Hb. rewrite (inf_LEN14_fast q H6 H258 Hb8), if_model_eq in E.   (* [14] *)
  match type of E with context [Core.Spec.PngModel.InflateFast.if_loop ?n ?c ?s] =>
    destruct (Core.Spec.PngModel.InflateFast.if_loop n c s) as [[s'|s'|s'|s' m|]|] eqn:El end; try discriminate E.
  - exists (Core.Spec.PngModel.InflateFast.IfStop s'). split; [reflexivity | exact I].
  - exists (Core.Spec.PngModel.InflateFast.IfEob s'). split; [reflexivity | exact I].
  - exfalso. cbv beta iota in E. injection E as <-. apply Hb.
    assert (Hx : Core.Spec.PngModel.InflateFast.y_exit (Core.Spec.PngModel.InflateFast.if_finish
      (Core.Spec.PngModel.InflateFast.if_ctx (fast_args q)) s' (Core.Spec.PngModel.InflateFast.ExBad m)) =
      Core.Spec.PngModel.InflateFast.ExBad m)
      by reflexivity.
    rewrite fast_res_notype; rewrite q5_mode, Hx; [reflexivity | discriminate].
Qed.

(** ** A TABLE trip that ends well leaves at LEN_ under Z_TREES *)

Ltac dsplit :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x eqn:?
         end.

Ltac conv_close Hb :=
  let H := fresh "H" in
  intro H;
  first [ discriminate H
        | (injection H as <-; exfalso; apply Hb; reflexivity)
        | (eexists; split; reflexivity) ].

Lemma cl_conv : forall c q q1, Core.Spec.PngModel.Inflate.n_flush c <> Core.Spec.PngModel.Inflate.Z_TREES ->
  Core.Spec.PngModel.Inflate14.inf_CODELENS14 c q = Core.Spec.PngModel.Inflate.InfCont q1 ->
    Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD ->
  exists qx, Core.Spec.PngModel.Inflate14.inf_CODELENS14 (Core.I3bL1.RtEntry.ctx_trees c) q =
    Core.Spec.PngModel.Inflate.InfLeave qx /\ Core.Spec.PngModel.Inflate.q_mode qx = Core.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold Core.Spec.PngModel.Inflate14.inf_CODELENS14. cbv zeta. cbn [Core.Spec.PngModel.Inflate.n_flush
    Core.I3bL1.RtEntry.ctx_trees].
  change (Z.eqb Core.Spec.PngModel.Inflate.Z_TREES Core.Spec.PngModel.Inflate.Z_TREES) with true.
  destruct (Z.eqb_spec (Core.Spec.PngModel.Inflate.n_flush c) Core.Spec.PngModel.Inflate.Z_TREES) as [E|_];
    [contradiction|].
  dsplit; conv_close Hb.
Qed.

Lemma ll_conv : forall c q q1, Core.Spec.PngModel.Inflate.n_flush c <> Core.Spec.PngModel.Inflate.Z_TREES ->
  Core.Spec.PngModel.Inflate14.inf_LENLENS14 c q = Core.Spec.PngModel.Inflate.InfCont q1 ->
    Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD ->
  exists qx, Core.Spec.PngModel.Inflate14.inf_LENLENS14 (Core.I3bL1.RtEntry.ctx_trees c) q =
    Core.Spec.PngModel.Inflate.InfLeave qx /\ Core.Spec.PngModel.Inflate.q_mode qx = Core.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold Core.Spec.PngModel.Inflate14.inf_LENLENS14. cbv zeta.
  dsplit; intro H;
    first [ discriminate H
          | (injection H as <-; exfalso; apply Hb; reflexivity)
          | exact (cl_conv c _ q1 HF H Hb) ].
Qed.

Lemma tb_conv : forall c q q1, Core.Spec.PngModel.Inflate.n_flush c <> Core.Spec.PngModel.Inflate.Z_TREES ->
  Core.Spec.PngModel.Inflate14.inf_TABLE14 c q = Core.Spec.PngModel.Inflate.InfCont q1 ->
    Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD ->
  exists qx, Core.Spec.PngModel.Inflate14.inf_TABLE14 (Core.I3bL1.RtEntry.ctx_trees c) q =
    Core.Spec.PngModel.Inflate.InfLeave qx /\ Core.Spec.PngModel.Inflate.q_mode qx = Core.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold Core.Spec.PngModel.Inflate14.inf_TABLE14. cbv zeta.
  dsplit; intro H;
    first [ discriminate H
          | (injection H as <-; exfalso; apply Hb; reflexivity)
          | exact (ll_conv c _ q1 HF H Hb) ].
Qed.

Lemma step_TABLE : forall c q, Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_TABLE ->
  Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate14.inf_TABLE14 c q.
Proof. intros c q Hm. unfold Core.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma step_LEN : forall c q, Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN ->
  Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate14.inf_LEN14 q.
Proof. intros c q Hm. unfold Core.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma step_LEN_ : forall c q, Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN_ ->
  Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate14.inf_LEN_14 q.
Proof. intros c q Hm. unfold Core.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma dyn_entry_of_table : forall c q q1, Core.Spec.PngModel.Inflate.n_flush c <> Core.Spec.PngModel.Inflate.Z_TREES ->
  Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_TABLE ->
  Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate.InfCont q1 ->
    Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD ->
  exists qx, Core.I3bL1.RtEntry.rt_dyn_entry c q = Some qx /\ Core.Spec.PngModel.Inflate14.inf_step14
    (Core.I3bL1.RtEntry.ctx_trees c) q = Core.Spec.PngModel.Inflate.InfLeave qx
             /\ Core.Spec.PngModel.Inflate.q_mode qx = Core.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF Hm Hs Hb.
  rewrite (step_TABLE c q Hm) in Hs.
  destruct (tb_conv c q q1 HF Hs Hb) as (qx & Ex & Mx).
  assert (E2 : Core.Spec.PngModel.Inflate14.inf_step14 (Core.I3bL1.RtEntry.ctx_trees c) q =
    Core.Spec.PngModel.Inflate.InfLeave qx) by (rewrite (step_TABLE _ q Hm); exact Ex).
  exists qx. split; [|split; [exact E2 | exact Mx]].
  unfold Core.I3bL1.RtEntry.rt_dyn_entry. rewrite Hm, E2, Mx. reflexivity.
Qed.

(** ** The fast call's arguments *)

Lemma fast_args_qmode : forall q m, fast_args (Core.Spec.PngModel.Inflate.qmode q m) = fast_args q.
Proof. reflexivity. Qed.

Lemma rt_fast_args_eq : forall q, Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN \/
  Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN_ ->
  6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br q) -> 258 <= Core.Spec.PngModel.Inflate.o_left
    (Core.Spec.PngModel.Inflate.q_ob q) ->
  ZBitsIn.br_bits (Core.Spec.PngModel.Inflate.q_br q) < 8 ->   (* [14] *)
  Core.ZL2.I3bRtW.rt_fast_args q = Some (fast_args q).
Proof.
  intros q Hm H6 H258 Hb8. unfold Core.ZL2.I3bRtW.rt_fast_args. cbv zeta.
  rewrite (proj2 (Z.leb_le 6 _) H6), (proj2 (Z.leb_le 258 _) H258), (proj2 (Z.ltb_lt _ 8) Hb8). cbn [andb].
  destruct Hm as [E|E]; rewrite E; reflexivity.
Qed.
