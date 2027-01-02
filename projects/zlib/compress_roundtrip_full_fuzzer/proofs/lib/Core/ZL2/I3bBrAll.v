(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bBrAll — every state the zmodel ref reaches is paired with a state RT reaches (pc-inflate,           ;
             I3b link 2). NEW.

    BridgeW/Infl/ILoop.loop_ok pairs the two loops' ends. [loop_all] pairs every state on the way: when RT's loop
    leaves with Z_STREAM_END, every state the zmodel ref reaches from an [inv]-related start is [inv]-related to a
    state RT's loop reaches ([inf_iter]). The proof is loop_ok's, over BridgeW/Infl/IStep.trip_ok.
    [inv_offset]: [inv] equates the offsets (BridgeM/IRelInfl.cur_rel). So RT's offset bound at its reached states
    bounds the zmodel ref's ([ref_off_all]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IStep Core.BridgeW.Infl.ILoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZTrack.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma inv_offset : forall w q, inv w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = Core.Spec.PngModel.Inflate.u_offset
  (Core.Spec.PngModel.Inflate.s_cur (Core.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q [[Hrel _] _]. exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj1 Hrel)))))). Qed.

Theorem loop_all : forall k c q w qf,
  ctx_rel FL c -> inv w q ->
  Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Some (Core.Spec.PngModel.Inflate.InfLeave qf) ->
    Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  forall n r, ZTrack.StepsN ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w r -> exists j q',
    Core.Spec.PngModel.Inflate14.inf_iter14 j c q = Some q' /\ inv r q'.
Proof.
  induction k as [|k IH]; intros c q w qf Hc Hi Hl Hret n r Sn; [discriminate Hl|].
  destruct n as [|n].
  { inversion Sn; subst. exists O, q. split; [reflexivity | exact Hi]. }
  inversion Sn as [| n' w0 u r0 Ed Su H1 H2 H3]; subst.
  pose proof (trip_ok c w q Hc Hi) as T.
  rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S in Hl.
  destruct (Core.Spec.PngModel.Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; cbn [step_ok] in T.
  - destruct (is_bad q1) eqn:Eb.
    + destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
      rewrite Hret in Hr. discriminate Hr.
    + assert (Hnb : Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD) by (unfold is_bad in Eb;
      intros E; rewrite E in Eb; discriminate Eb).
      destruct (T Hnb) as (w' & Ew & Hi').
      rewrite Ed in Ew. injection Ew as <-.
      destruct (IH c q1 u qf Hc Hi' Hl Hret n r Su) as (j & q' & Ej & Hq').
      exists (S j), q'. split; [| exact Hq']. cbn [Core.Spec.PngModel.Inflate14.inf_iter14]. rewrite Es. exact Ej.
  - injection Hl as <-. destruct (T Hret) as (w' & Ew & _). rewrite Ed in Ew. discriminate Ew.
  - discriminate Hl.
  - discriminate Hl.
  - discriminate Hl.
Qed.

(** RT's offset bound at the states its loop reaches bounds every state the zmodel ref reaches. *)
Corollary ref_off_all : forall W k c q w qf,
  ctx_rel FL c -> inv w q ->
  Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Some (Core.Spec.PngModel.Inflate.InfLeave qf) ->
    Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  (forall j q', Core.Spec.PngModel.Inflate14.inf_iter14 j c q = Some q' -> Core.Spec.PngModel.Inflate.u_offset
    (Core.Spec.PngModel.Inflate.s_cur (Core.Spec.PngModel.Inflate.q_st q')) <= W) ->
  forall r, ZSem.Steps ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w r ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s r) <= W.
Proof.
  intros W k c q w qf Hc Hi Hl Hret HW r Sr.
  destruct (ZTrack.Steps_StepsN _ _ _ _ Sr) as (n & Sn).
  destruct (loop_all k c q w qf Hc Hi Hl Hret n r Sn) as (j & q' & Ej & Hq').
  rewrite (inv_offset r q' Hq'). exact (HW j q' Ej).
Qed.
