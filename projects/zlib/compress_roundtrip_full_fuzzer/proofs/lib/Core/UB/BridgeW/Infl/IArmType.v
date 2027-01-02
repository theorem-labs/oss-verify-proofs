(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                         (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmType — pair I7 of           TYPE and TYPEDO.

    TYPE falls through to TYPEDO without setting the mode (flush is [Z_NO_FLUSH]).  TYPEDO
    either ends the stream (last block seen: BYTEBITS, then CHECK) or reads the three block
    header bits and moves to STORED, LEN_ with the fixed tables ([IFixed]), TABLE, or BAD. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_TYPEDO_ok : forall c w q,
  ctx_rel FL c -> icore w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPEDO \/
    UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE ->
  step_ok (InflateArmsU.arm_TYPEDO ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate.inf_TYPEDO c q).
Proof.
  intros c w q [Hfl _] H Hm.
  assert (Hq : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (destruct Hm as [E|E]; rewrite
    E; discriminate).
  unfold InflateArmsU.arm_TYPEDO, UB.Spec.PngModel.Inflate.inf_TYPEDO. cbv zeta. s5red.
  rewrite (icore_last_eq w q H), Hfl, fl_trees_s5, fl_trees_rt.
  destruct (UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) =? 0)
    eqn:EL; cbn [negb].
  - (* last = 0: the three block-header bits *)
    destruct (UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Enb.
    2: { apply step_leave_ok. exact (icore_ret w q H). }
    destruct (icore_needbits w q _ b 3 H eq_refl ltac:(lia) Enb) as (E3 & H1 & L3).
    s5step E3.
    s5step (icore_bits _ _ b 1 H1 eq_refl ltac:(lia)).
    pose proof (icore_last _ _ (ZBitsIn.br_bits_of 1 b) H1) as H2.
    destruct (icore_dropbits _ _ b 1 H2 eq_refl ltac:(lia)) as (E4 & H3).
    s5step E4.
    s5step (icore_bits _ _ (ZBitsIn.br_dropbits 1 b) 2 H3 eq_refl ltac:(lia)).
    assert (L2 : 0 <= 2 <= ZBitsIn.br_bits (ZBitsIn.br_dropbits 1 b))
      by (cbn [ZBitsIn.br_bits ZBitsIn.br_dropbits]; lia).
    destruct (ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits 1 b) =? 0) eqn:T0; s5red.
    + (* stored *)
      pose proof (icore_modez _ _ UB.Spec.PngModel.Inflate.M_STORED ubsan_halts.ZlibSpec.zmodel.InflateState.STORED H3
        eq_refl Hq) as H4.
      destruct (icore_dropbits _ _ (ZBitsIn.br_dropbits 1 b) 2 H4 eq_refl L2) as (E5 & H5).
      rewrite E5. apply step_cont_ok. split; [exact H5|].
      apply imode_stored. reflexivity.
    + destruct (ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits 1 b) =? 1) eqn:T1; s5red.
      * (* fixed *)
        pose proof (icore_fixed _ _ H3) as H4.
        pose proof (icore_modez _ _ UB.Spec.PngModel.Inflate.M_LEN_ ubsan_halts.ZlibSpec.zmodel.InflateState.LEN_ H4
          eq_refl Hq) as H5.
        destruct (icore_dropbits _ _ (ZBitsIn.br_dropbits 1 b) 2 H5 eq_refl L2) as (E6 & H6).
        rewrite E6. apply step_cont_ok. split; [exact H6|].
        apply imode_len_; [reflexivity|].
        unfold tviews_blk. cbv zeta. rewrite wbr_s. autorewrite with s5w s5i_mode.
        unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables. autorewrite with s5i_distbits s5i_distcode
          s5i_lenbits s5i_lencode.
        cbn [UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qmode
          UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.fixedtables
          UB.Spec.PngModel.Inflate.set_distbits
             UB.Spec.PngModel.Inflate.set_distcode UB.Spec.PngModel.Inflate.set_lenbits
               UB.Spec.PngModel.Inflate.set_lencode UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.t_lencode
               UB.Spec.PngModel.Inflate.t_distcode].
        exact (conj (tview_lenfix _ _) (tview_distfix _ _)).
      * destruct (ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits 1 b) =? 2) eqn:T2; s5red.
        -- (* dynamic *)
           pose proof (icore_modez _ _ UB.Spec.PngModel.Inflate.M_TABLE ubsan_halts.ZlibSpec.zmodel.InflateState.TABLE
             H3 eq_refl Hq) as H4.
           destruct (icore_dropbits _ _ (ZBitsIn.br_dropbits 1 b) 2 H4 eq_refl L2) as (E5 & H5).
           rewrite E5. apply step_cont_ok. split; [exact H5|].
           apply imode_table. reflexivity.
        -- (* invalid block type: BAD *)
           apply step_bad_ok. reflexivity.
  - (* last <> 0: BYTEBITS, then CHECK *)
    destruct (icore_bytebits w q _ H eq_refl) as (Eb & H1).
    s5step Eb.
    apply step_cont_ok. split.
    + exact (icore_modez _ _ UB.Spec.PngModel.Inflate.M_CHECK ubsan_halts.ZlibSpec.zmodel.InflateState.CHECK H1 eq_refl
      Hq).
    + apply imode_check. reflexivity.
Qed.

Lemma arm_TYPE_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE ->
  step_ok (InflateArmsU.arm_TYPE ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate.inf_TYPE c q).
Proof.
  intros c w q Hc [H _] Hm.
  unfold InflateArmsU.arm_TYPE, UB.Spec.PngModel.Inflate.inf_TYPE.
  rewrite (proj1 Hc), fl_type_s5, fl_type_rt.
  exact (arm_TYPEDO_ok c w q Hc H (or_intror Hm)).
Qed.

End RtBudS.
