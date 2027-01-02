(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* BridgeW twin of                         (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmType — pair I7 of           TYPE and TYPEDO.

    TYPE falls through to TYPEDO without setting the mode (flush is [Z_NO_FLUSH]).  TYPEDO
    either ends the stream (last block seen: BYTEBITS, then CHECK) or reads the three block
    header bits and moves to STORED, LEN_ with the fixed tables ([IFixed]), TABLE, or BAD. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IBits Core.BridgeW.Infl.IFixed Core.BridgeW.Infl.IArmTypeKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma arm_TYPEDO_ok : forall c w q,
  ctx_rel FL c -> icore w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_TYPEDO \/
    Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_TYPE ->
  step_ok (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPEDO ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (Core.Spec.PngModel.Inflate.inf_TYPEDO c q).
Proof.
  intros c w q [Hfl _] H Hm.
  assert (Hq : Core.Spec.PngModel.Inflate.q_mode q <> Core.Spec.PngModel.Inflate.M_HEAD) by (destruct Hm as [E|E];
    rewrite E; discriminate).
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPEDO, Core.Spec.PngModel.Inflate.inf_TYPEDO. cbv zeta. s5red.
  rewrite (icore_last_eq w q H), Hfl, fl_trees_s5, fl_trees_rt.
  destruct (Core.Spec.PngModel.Inflate.h_last (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) =?
    0) eqn:EL; cbn [negb].
  - (* last = 0: the three block-header bits *)
    destruct (Core.Spec.PngModel.Inflate.inf_nb 3 (Core.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Enb.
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
      pose proof (icore_modez _ _ Core.Spec.PngModel.Inflate.M_STORED ubsan_halts.ZlibSpec.zmodel.InflateState.STORED H3
        eq_refl Hq) as H4.
      destruct (icore_dropbits _ _ (ZBitsIn.br_dropbits 1 b) 2 H4 eq_refl L2) as (E5 & H5).
      rewrite E5. apply step_cont_ok. split; [exact H5|].
      apply imode_stored. reflexivity.
    + destruct (ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits 1 b) =? 1) eqn:T1; s5red.
      * (* fixed *)
        pose proof (icore_fixed _ _ H3) as H4.
        pose proof (icore_modez _ _ Core.Spec.PngModel.Inflate.M_LEN_ ubsan_halts.ZlibSpec.zmodel.InflateState.LEN_ H4
          eq_refl Hq) as H5.
        destruct (icore_dropbits _ _ (ZBitsIn.br_dropbits 1 b) 2 H5 eq_refl L2) as (E6 & H6).
        rewrite E6. apply step_cont_ok. split; [exact H6|].
        apply imode_len_; [reflexivity|].
        unfold tviews_blk. cbv zeta. rewrite wbr_s. autorewrite with s5w s5i_mode.
        unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables. autorewrite with s5i_distbits s5i_distcode
          s5i_lenbits s5i_lencode.
        cbn [Core.Spec.PngModel.Inflate.q_st Core.Spec.PngModel.Inflate.qset_br Core.Spec.PngModel.Inflate.qmode
          Core.Spec.PngModel.Inflate.qset_st Core.Spec.PngModel.Inflate.set_mode Core.Spec.PngModel.Inflate.fixedtables
          Core.Spec.PngModel.Inflate.set_distbits
             Core.Spec.PngModel.Inflate.set_distcode Core.Spec.PngModel.Inflate.set_lenbits
               Core.Spec.PngModel.Inflate.set_lencode Core.Spec.PngModel.Inflate.s_tab
               Core.Spec.PngModel.Inflate.t_lencode Core.Spec.PngModel.Inflate.t_distcode].
        exact (conj (tview_lenfix _ _) (tview_distfix _ _)).
      * destruct (ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits 1 b) =? 2) eqn:T2; s5red.
        -- (* dynamic *)
           pose proof (icore_modez _ _ Core.Spec.PngModel.Inflate.M_TABLE ubsan_halts.ZlibSpec.zmodel.InflateState.TABLE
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
    + exact (icore_modez _ _ Core.Spec.PngModel.Inflate.M_CHECK ubsan_halts.ZlibSpec.zmodel.InflateState.CHECK H1
      eq_refl Hq).
    + apply imode_check. reflexivity.
Qed.

Lemma arm_TYPE_ok : forall c w q,
  ctx_rel FL c -> inv w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_TYPE ->
  step_ok (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPE ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (Core.Spec.PngModel.Inflate.inf_TYPE c q).
Proof.
  intros c w q Hc [H _] Hm.
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPE, Core.Spec.PngModel.Inflate.inf_TYPE.
  rewrite (proj1 Hc), fl_type_s5, fl_type_rt.
  exact (arm_TYPEDO_ok c w q Hc H (or_intror Hm)).
Qed.
