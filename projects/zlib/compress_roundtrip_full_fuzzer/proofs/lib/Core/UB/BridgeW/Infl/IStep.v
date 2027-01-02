(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                      (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(* BridgeW twin of                      (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IStep — one trip of the mode machine (pair I3, the step half).

    S5's [dispatch] is an [if] chain on the integer mode, RT's [inf_step] a [match] on the
    [Mode]; [hdr_rel] equates S5's mode with [m_val] of RT's, so the two select the same
    arm.  [trip_ok] is the union of the per-arm lemmas over the modes [imode] admits. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmHead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmCheck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTable.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inv_mode : forall w q, inv w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.q_mode q).
Proof. intros w q [[Hrel _] _]. exact (proj1 (proj1 (proj1 Hrel))). Qed.

End RtBudS.
Ltac dispatch_to m :=
  unfold InflateArmsU.dispatch, ubsan_halts.ZlibSpec.zmodel.InflateState.abind,
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs;
  match goal with H : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ?w)
    = _ |- _ => rewrite H end;
  cbn [UB.Spec.PngModel.Inflate.m_val];
  cbv [ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD ubsan_halts.ZlibSpec.zmodel.InflateState.FLAGS
    ubsan_halts.ZlibSpec.zmodel.InflateState.TIME ubsan_halts.ZlibSpec.zmodel.InflateState.OS
    ubsan_halts.ZlibSpec.zmodel.InflateState.EXLEN ubsan_halts.ZlibSpec.zmodel.InflateState.EXTRA
    ubsan_halts.ZlibSpec.zmodel.InflateState.NAME ubsan_halts.ZlibSpec.zmodel.InflateState.COMMENT
    ubsan_halts.ZlibSpec.zmodel.InflateState.HCRC ubsan_halts.ZlibSpec.zmodel.InflateState.DICTID
       ubsan_halts.ZlibSpec.zmodel.InflateState.DICT ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE
         ubsan_halts.ZlibSpec.zmodel.InflateState.TYPEDO ubsan_halts.ZlibSpec.zmodel.InflateState.STORED
         ubsan_halts.ZlibSpec.zmodel.InflateState.COPY_ ubsan_halts.ZlibSpec.zmodel.InflateState.COPY
         ubsan_halts.ZlibSpec.zmodel.InflateState.TABLE ubsan_halts.ZlibSpec.zmodel.InflateState.LENLENS
         ubsan_halts.ZlibSpec.zmodel.InflateState.CODELENS
       ubsan_halts.ZlibSpec.zmodel.InflateState.LEN_ ubsan_halts.ZlibSpec.zmodel.InflateState.LEN
         ubsan_halts.ZlibSpec.zmodel.InflateState.LENEXT ubsan_halts.ZlibSpec.zmodel.InflateState.DIST
         ubsan_halts.ZlibSpec.zmodel.InflateState.DISTEXT ubsan_halts.ZlibSpec.zmodel.InflateState.MATCH
         ubsan_halts.ZlibSpec.zmodel.InflateState.LIT ubsan_halts.ZlibSpec.zmodel.InflateState.CHECK
         ubsan_halts.ZlibSpec.zmodel.InflateState.LENGTH ubsan_halts.ZlibSpec.zmodel.InflateState.DONE
       ubsan_halts.ZlibSpec.zmodel.InflateState.BAD ubsan_halts.ZlibSpec.zmodel.InflateState.MEM];
  cbn [Z.eqb Pos.eqb].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem trip_ok : forall c w q,
  ctx_rel FL c -> inv w q ->
  step_ok (InflateArmsU.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate14.inf_step14 c q).
Proof.
  intros c w q Hc Hi.
  pose proof (inv_mode w q Hi) as Hm.
  pose proof Hi as [_ Hmd]. unfold imode in Hmd.
  unfold UB.Spec.PngModel.Inflate14.inf_step14. revert Hm Hmd.
  destruct (UB.Spec.PngModel.Inflate.q_mode q) eqn:E; intros Hm Hmd; cbv zeta in Hmd; try contradiction; dispatch_to E.
  - apply arm_HEAD_ok; assumption.
  - apply (arm_FLAGS_gz_ok c); assumption.
  - apply arm_DICTID_ok; assumption.
  - apply arm_TYPE_ok; assumption.
  - apply arm_TYPEDO_ok; [assumption | exact (proj1 Hi) | left; assumption].
  - apply arm_STORED_ok; assumption.
  - apply arm_COPY__ok; [exact (proj1 Hi) | assumption | exact Hmd].
  - apply arm_COPY_ok; [exact (proj1 Hi) | assumption | exact Hmd].
  - apply arm_TABLE_ok; assumption.
  - apply arm_LEN__ok; assumption.
  - apply arm_LEN_ok; assumption.
  - apply arm_MATCH_ok; assumption.
  - apply arm_LIT_ok; assumption.
  - apply arm_CHECK_ok; assumption.
Qed.

End RtBudS.
