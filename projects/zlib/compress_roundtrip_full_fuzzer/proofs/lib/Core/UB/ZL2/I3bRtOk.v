(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bRtOk — RT's successful call, read at the states its loop reaches (pc-inflate,           ;        I3b
      link 2). NEW.

    When RT's loop leaves with Z_STREAM_END:
    - [iter_suffix]: from every state its trips reach, the loop still leaves the same way;
    - [cont_not_bad] / [step_not_fuel]: no trip from a reached state ends at BAD or runs out of fuel;
    - [fast_ok_of_LEN]: a fast call that ends a trip well (InfCont, not BAD) ended its loop at a guard stop or an end
      of block (InflateFast's IfStop / IfEob), never IfBad / IfFuel / IfCont;
    - [tb_conv] (with [ll_conv], [cl_conv]): a TABLE trip that ends well under any flush but Z_TREES leaves at LEN_
      under Z_TREES (the converse of               's I3bL1/UB.I3bL1.RtEntry.tb_trees); [dyn_entry_of_table]: so
      [rt_dyn_entry] names that LEN_ state. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** The loop from a reached state *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iter_suffix : forall j k c q q' qf, UB.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (UB.Spec.PngModel.Inflate.InfLeave qf) ->
  UB.Spec.PngModel.Inflate14.inf_iter14 j c q = Some q' -> exists k', UB.Spec.PngModel.Inflate14.inf_loop14 k' c q' =
    Some (UB.Spec.PngModel.Inflate.InfLeave qf).
Proof.
  induction j as [|j IH]; intros k c q q' qf Hl Hi.
  - injection Hi as <-. exists k. exact Hl.
  - cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in Hi.
    destruct (UB.Spec.PngModel.Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; try discriminate Hi.
    destruct k as [|k]; [discriminate Hl|]. rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hl.
    exact (IH k c q1 q' qf Hl Hi).
Qed.

Lemma cont_not_bad : forall k c q qf, UB.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (UB.Spec.PngModel.Inflate.InfLeave qf) ->
  UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  forall q1, UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q1 ->
    UB.Spec.PngModel.Inflate.q_mode q1 <> UB.Spec.PngModel.Inflate.M_BAD.
Proof.
  intros [|k] c q qf Hl Hret q1 Hs Hb; [discriminate Hl|].
  rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, Hs in Hl.
  assert (Eb : is_bad q1 = true) by (unfold is_bad; rewrite Hb; reflexivity).
  destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
  rewrite Hret in Hr. discriminate Hr.
Qed.

Lemma step_not_fuel : forall k c q qf, UB.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (UB.Spec.PngModel.Inflate.InfLeave qf) -> UB.Spec.PngModel.Inflate14.inf_step14 c q <>
  UB.Spec.PngModel.Inflate.InfFuel.
Proof.
  intros [|k] c q qf Hl E; [discriminate Hl|]. rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, E in Hl. discriminate
    Hl.
Qed.

(** ** The fast call of a trip that ends well *)

Lemma fast_ok_of_LEN : forall q q1, 6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <=
  UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q) ->
  ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) < 8 ->   (* [14] zlib 1.4's fast path also asks bits < 8 *)
  UB.Spec.PngModel.Inflate14.inf_LEN14 q = UB.Spec.PngModel.Inflate.InfCont q1 -> UB.Spec.PngModel.Inflate.q_mode q1 <>
    UB.Spec.PngModel.Inflate.M_BAD ->
  exists r, UB.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end
    (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) - UB.Spec.PngModel.InflateFast.f_out
    (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)))))
              (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)) =
                Some r
    /\ match r with UB.Spec.PngModel.InflateFast.IfStop _ | UB.Spec.PngModel.InflateFast.IfEob _ => True | _ => False
      end.
Proof.
  intros q q1 H6 H258 Hb8 E Hb. rewrite (inf_LEN14_fast q H6 H258 Hb8), if_model_eq in E.   (* [14] *)
  match type of E with context [UB.Spec.PngModel.InflateFast.if_loop ?n ?c ?s] =>
    destruct (UB.Spec.PngModel.InflateFast.if_loop n c s) as [[s'|s'|s'|s' m|]|] eqn:El end; try discriminate E.
  - exists (UB.Spec.PngModel.InflateFast.IfStop s'). split; [reflexivity | exact I].
  - exists (UB.Spec.PngModel.InflateFast.IfEob s'). split; [reflexivity | exact I].
  - exfalso. cbv beta iota in E. injection E as <-. apply Hb.
    assert (Hx : UB.Spec.PngModel.InflateFast.y_exit (UB.Spec.PngModel.InflateFast.if_finish
      (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) s' (UB.Spec.PngModel.InflateFast.ExBad m)) =
      UB.Spec.PngModel.InflateFast.ExBad m)
      by reflexivity.
    rewrite fast_res_notype; rewrite q5_mode, Hx; [reflexivity | discriminate].
Qed.

(** ** A TABLE trip that ends well leaves at LEN_ under Z_TREES *)

End RtBudS.
Ltac dsplit :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x eqn:?
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac conv_close Hb :=
  let H := fresh "H" in
  intro H;
  first [ discriminate H
        | (injection H as <-; exfalso; apply Hb; reflexivity)
        | (eexists; split; reflexivity) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma cl_conv : forall c q q1, UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES ->
  UB.Spec.PngModel.Inflate14.inf_CODELENS14 c q = UB.Spec.PngModel.Inflate.InfCont q1 -> UB.Spec.PngModel.Inflate.q_mode
    q1 <> UB.Spec.PngModel.Inflate.M_BAD ->
  exists qx, UB.Spec.PngModel.Inflate14.inf_CODELENS14 (UB.I3bL1.RtEntry.ctx_trees c) q =
    UB.Spec.PngModel.Inflate.InfLeave qx /\ UB.Spec.PngModel.Inflate.q_mode qx = UB.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold UB.Spec.PngModel.Inflate14.inf_CODELENS14. cbv zeta. cbn [UB.Spec.PngModel.Inflate.n_flush
    UB.I3bL1.RtEntry.ctx_trees].
  change (Z.eqb UB.Spec.PngModel.Inflate.Z_TREES UB.Spec.PngModel.Inflate.Z_TREES) with true.
  destruct (Z.eqb_spec (UB.Spec.PngModel.Inflate.n_flush c) UB.Spec.PngModel.Inflate.Z_TREES) as [E|_];
    [contradiction|].
  dsplit; conv_close Hb.
Qed.

Lemma ll_conv : forall c q q1, UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES ->
  UB.Spec.PngModel.Inflate14.inf_LENLENS14 c q = UB.Spec.PngModel.Inflate.InfCont q1 -> UB.Spec.PngModel.Inflate.q_mode
    q1 <> UB.Spec.PngModel.Inflate.M_BAD ->
  exists qx, UB.Spec.PngModel.Inflate14.inf_LENLENS14 (UB.I3bL1.RtEntry.ctx_trees c) q =
    UB.Spec.PngModel.Inflate.InfLeave qx /\ UB.Spec.PngModel.Inflate.q_mode qx = UB.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold UB.Spec.PngModel.Inflate14.inf_LENLENS14. cbv zeta.
  dsplit; intro H;
    first [ discriminate H
          | (injection H as <-; exfalso; apply Hb; reflexivity)
          | exact (cl_conv c _ q1 HF H Hb) ].
Qed.

Lemma tb_conv : forall c q q1, UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES ->
  UB.Spec.PngModel.Inflate14.inf_TABLE14 c q = UB.Spec.PngModel.Inflate.InfCont q1 -> UB.Spec.PngModel.Inflate.q_mode q1
    <> UB.Spec.PngModel.Inflate.M_BAD ->
  exists qx, UB.Spec.PngModel.Inflate14.inf_TABLE14 (UB.I3bL1.RtEntry.ctx_trees c) q = UB.Spec.PngModel.Inflate.InfLeave
    qx /\ UB.Spec.PngModel.Inflate.q_mode qx = UB.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF H Hb. revert H.
  unfold UB.Spec.PngModel.Inflate14.inf_TABLE14. cbv zeta.
  dsplit; intro H;
    first [ discriminate H
          | (injection H as <-; exfalso; apply Hb; reflexivity)
          | exact (ll_conv c _ q1 HF H Hb) ].
Qed.

Lemma step_TABLE : forall c q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TABLE ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate14.inf_TABLE14 c q.
Proof. intros c q Hm. unfold UB.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma step_LEN : forall c q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate14.inf_LEN14 q.
Proof. intros c q Hm. unfold UB.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma step_LEN_ : forall c q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN_ ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate14.inf_LEN_14 q.
Proof. intros c q Hm. unfold UB.Spec.PngModel.Inflate14.inf_step14. rewrite Hm. reflexivity. Qed.

Lemma dyn_entry_of_table : forall c q q1, UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES ->
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TABLE ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q1 -> UB.Spec.PngModel.Inflate.q_mode q1
    <> UB.Spec.PngModel.Inflate.M_BAD ->
  exists qx, UB.I3bL1.RtEntry.rt_dyn_entry c q = Some qx /\ UB.Spec.PngModel.Inflate14.inf_step14
    (UB.I3bL1.RtEntry.ctx_trees c) q = UB.Spec.PngModel.Inflate.InfLeave qx
             /\ UB.Spec.PngModel.Inflate.q_mode qx = UB.Spec.PngModel.Inflate.M_LEN_.
Proof.
  intros c q q1 HF Hm Hs Hb.
  rewrite (step_TABLE c q Hm) in Hs.
  destruct (tb_conv c q q1 HF Hs Hb) as (qx & Ex & Mx).
  assert (E2 : UB.Spec.PngModel.Inflate14.inf_step14 (UB.I3bL1.RtEntry.ctx_trees c) q =
    UB.Spec.PngModel.Inflate.InfLeave qx) by (rewrite (step_TABLE _ q Hm); exact Ex).
  exists qx. split; [|split; [exact E2 | exact Mx]].
  unfold UB.I3bL1.RtEntry.rt_dyn_entry. rewrite Hm, E2, Mx. reflexivity.
Qed.

(** ** The fast call's arguments *)

Lemma fast_args_qmode : forall q m, fast_args (UB.Spec.PngModel.Inflate.qmode q m) = fast_args q.
Proof. reflexivity. Qed.

Lemma rt_fast_args_eq : forall q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN \/
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN_ ->
  6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q) ->
  ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) < 8 ->   (* [14] *)
  UB.ZL2.I3bRtW.rt_fast_args q = Some (fast_args q).
Proof.
  intros q Hm H6 H258 Hb8. unfold UB.ZL2.I3bRtW.rt_fast_args. cbv zeta.
  rewrite (proj2 (Z.leb_le 6 _) H6), (proj2 (Z.leb_le 258 _) H258), (proj2 (Z.ltb_lt _ 8) Hb8). cbn [andb].
  destruct Hm as [E|E]; rewrite E; reflexivity.
Qed.

End RtBudS.
