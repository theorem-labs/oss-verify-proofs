(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(* BridgeW twin of                               (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmTableLLens — pair I9: the LENLENS arm, S5 vs RT.

    S5's [lenlens_while1] / [lenlens_while2] (fuel 19 each) against RT's [ll_go] / [ll_zero]
    (fuel 19 each), trip for trip; then the CODES table ([ITree.inflate_table_sim] at 0,
    root 7, 19 lengths) and the fall into CODELENS ([UB.BridgeW.Infl.IArmTableCTail.cl_ok]).  After the two
    loops every [lens[order[j]]], [j < 19], has been written with a 3-bit value or 0, and
    [order] covers [0..18], so the CODES table sees 19 lengths of at most 7. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.Inftrees. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.ItZ.InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableCLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableCTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** LENLENS's partial state: [h] lengths read, every [lens[order[j]]] with [j < h] at most 7. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition llinv (q0 : UB.Spec.PngModel.Inflate.InfSt) (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (h : Z) (l :
  Base.zarr) (b : ZBitsIn.BR) : Prop :=
  icore w (put_cl q0 (UB.Spec.PngModel.Inflate.mkClSt h l b))
  /\ 0 <= h <= 19
  /\ (forall i, 0 <= i < 19 -> (exists j, 0 <= j < h /\ UB.Spec.PngModel.Inflate.inf_order j = i) -> 0 <= l i <= 7).

Lemma llinv_write : forall l h v, 0 <= h < 19 -> 0 <= v <= 7 ->
  (forall i, 0 <= i < 19 -> (exists j, 0 <= j < h /\ UB.Spec.PngModel.Inflate.inf_order j = i) -> 0 <= l i <= 7) ->
  forall i, 0 <= i < 19 -> (exists j, 0 <= j < h + 1 /\ UB.Spec.PngModel.Inflate.inf_order j = i) ->
    0 <= Base.zset l (UB.Spec.PngModel.Inflate.inf_order h) v i <= 7.
Proof.
  intros l h v Hh Hv Hl i Hi [j [Hj Ej]].
  destruct (Z.eq_dec i (UB.Spec.PngModel.Inflate.inf_order h)) as [->|Hne].
  - rewrite Base.zset_same. exact Hv.
  - rewrite Base.zset_other by exact Hne. apply Hl; [exact Hi|]. exists j. split; [|exact Ej].
    assert (j <> h) by (intros ->; congruence). lia.
Qed.

Lemma ll_go_sim : forall q0 f w h l b h' l' b',
  UB.Spec.PngModel.Inflate.b_ncode (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q0)) <= 19 ->
  llinv q0 w h l b ->
  UB.Spec.PngModel.Inflate.ll_go f (UB.Spec.PngModel.Inflate.b_ncode (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q0))) h l b = UB.Spec.PngModel.Inflate.LlOk h' l' b' ->
  exists w', InflateArmsU.lenlens_while1 f w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w' /\ llinv q0 w' h' l'
    b'.
Proof.
  intros q0 f. induction f as [|f IH]; intros w h l b h' l' b' Hnc HI Hg.
  - cbn [UB.Spec.PngModel.Inflate.ll_go] in Hg. injection Hg as <- <- <-. exists w. split; [reflexivity | exact HI].
  - pose proof HI as (Hc & Hh & Hl).
    pose proof (icore_bld _ _ Hc) as (Hnc' & _ & _ & Hhv & Hll & Hlr & _).
    unfold put_cl in Hnc', Hhv, Hlr. rt_cbn_in Hnc'. rt_cbn_in Hhv. rt_cbn_in Hlr.
    pose proof (icore_brel _ _ Hc) as Hb. unfold put_cl in Hb. rt_cbn_in Hb.
    pose proof (icore_b8 _ _ Hc) as H8. unfold put_cl in H8. rt_cbn_in H8.
    cbn [UB.Spec.PngModel.Inflate.ll_go] in Hg. revert Hg.
    cbn [InflateArmsU.lenlens_while1]. rewrite abind_gs. cbv beta.
    rewrite Hhv, Hnc'.
    destruct (Z.ltb_spec h (UB.Spec.PngModel.Inflate.b_ncode (UB.Spec.PngModel.Inflate.s_bld
      (UB.Spec.PngModel.Inflate.q_st q0)))) as [Lt|Ge].
    2: { intros Hg. injection Hg as <- <- <-. exists w. split; [reflexivity | exact HI]. }
    destruct (UB.Spec.PngModel.Inflate.inf_nb 3 b) as [b1|b1] eqn:Hn; [|intros Hg; discriminate Hg].
    intros Hg.
    pose proof (order_get h ltac:(lia)) as [Eo Ho].
    destruct (needbits_sim w b b1 3 Hb ltac:(lia) Hn) as (En & Hb1 & Hge & Hin1 & Hsum1).
    pose proof (nb_b8 _ _ _ Hn H8) as H81.
    pose proof (bits_of_nonneg 3 b1 ltac:(lia)) as Hv3.
    rewrite (abind_ARun _ _ _ _ _ En). cbv beta.
    rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 3 Hb1 ltac:(lia))). cbv beta.
    rewrite abind_gs. cbv beta.
    rewrite abind_setlens. cbv beta.
    rewrite abind_us. cbv beta.
    match goal with |- exists _, ubsan_halts.ZlibSpec.zmodel.InflateState.abind
      (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS 3) _ ?W3 = _ /\ _ =>
      assert (I3 : icore W3 (put_cl q0 (UB.Spec.PngModel.Inflate.mkClSt (h + 1) (Base.zset l
        (UB.Spec.PngModel.Inflate.inf_order h) (ZBitsIn.br_bits_of 3 b1)) b1)))
    end.
    { eapply icore_req.
      - eapply (icore_have _ _ _ _ (h + 1)).
        + eapply (icore_lens _ _ _ _ (Base.zset l (UB.Spec.PngModel.Inflate.inf_order h) (ZBitsIn.br_bits_of 3 b1))).
          * apply icore_br; [exact Hc|]. unfold put_cl. rt_cbn.
            exact (brf_intro w b b1 Hb1 Hin1 Hsum1 H81).
          * reflexivity.
          * rewrite arr_len_set. autorewrite with s5wbr. exact Hll.
          * autorewrite with s5wbr. rewrite Hhv, Eo, (wrap16_id (ZBitsIn.br_bits_of 3 b1)) by lia.
            apply arr_rel_set; [exact Hlr | rewrite Hll; unfold NLENS; lia].
        + reflexivity.
        + autorewrite with s5w s5i_lens s5wbr. rewrite Hhv. try apply wrap32_id. lia.
      - reflexivity. }
    pose proof (icore_brel _ _ I3) as Hb3. unfold put_cl in Hb3. rt_cbn_in Hb3.
    destruct (dropbits_sim _ b1 3 Hb3 ltac:(lia)) as (Ed3 & Hbd3).
    rewrite (abind_ARun _ _ _ _ _ Ed3). cbv beta.
    assert (I4 : icore (wbr _ (ZBitsIn.br_dropbits 3 b1)) _)
      by (apply icore_br; [exact I3 | unfold put_cl; rt_cbn; exact (brf_drop _ b1 3 Hbd3 ltac:(lia) H81)]).
    match goal with |- exists _, InflateArmsU.lenlens_while1 f ?W4 = _ /\ _ =>
      assert (HI4 : llinv q0 W4 (h + 1) (Base.zset l (UB.Spec.PngModel.Inflate.inf_order h) (ZBitsIn.br_bits_of 3 b1))
        (ZBitsIn.br_dropbits 3 b1))
    end.
    { split; [eapply icore_req; [exact I4 | reflexivity]|]. split; [lia|].
      apply llinv_write; [lia | lia | exact Hl]. }
    destruct (IH _ _ _ _ _ _ _ Hnc HI4 Hg) as (w' & E' & HI').
    exists w'. split; [exact E' | exact HI'].
Qed.

Lemma ll_zero_sim : forall q0 f w h l b h' l',
  llinv q0 w h l b -> UB.Spec.PngModel.Inflate.ll_zero f h l = (h', l') ->
  exists w', InflateArmsU.lenlens_while2 f w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w' /\ llinv q0 w' h' l'
    b.
Proof.
  intros q0 f. induction f as [|f IH]; intros w h l b h' l' HI Hz.
  - cbn [UB.Spec.PngModel.Inflate.ll_zero] in Hz. injection Hz as <- <-. exists w. split; [reflexivity | exact HI].
  - pose proof HI as (Hc & Hh & Hl).
    pose proof (icore_bld _ _ Hc) as (_ & _ & _ & Hhv & Hll & Hlr & _).
    unfold put_cl in Hhv, Hlr. rt_cbn_in Hhv. rt_cbn_in Hlr.
    cbn [UB.Spec.PngModel.Inflate.ll_zero] in Hz. revert Hz.
    cbn [InflateArmsU.lenlens_while2]. rewrite abind_gs. cbv beta.
    rewrite Hhv.
    destruct (Z.ltb_spec h 19) as [Lt|Ge].
    2: { intros Hz. injection Hz as <- <-. exists w. split; [reflexivity | exact HI]. }
    intros Hz.
    pose proof (order_get h ltac:(lia)) as [Eo Ho].
    rewrite abind_setlens. cbv beta.
    rewrite abind_us. cbv beta.
    match goal with |- exists _, InflateArmsU.lenlens_while2 f ?W2 = _ /\ _ =>
      assert (HI2 : llinv q0 W2 (h + 1) (Base.zset l (UB.Spec.PngModel.Inflate.inf_order h) 0) b) end.
    { split.
      - eapply icore_req.
        + eapply (icore_have _ _ _ _ (h + 1)).
          * eapply (icore_lens _ _ _ _ (Base.zset l (UB.Spec.PngModel.Inflate.inf_order h) 0)).
            -- exact Hc.
            -- reflexivity.
            -- rewrite arr_len_set. exact Hll.
            -- rewrite Eo. change (wrap16 0) with 0.
               apply arr_rel_set; [exact Hlr | rewrite Hll; unfold NLENS; lia].
          * reflexivity.
          * autorewrite with s5w s5i_lens. rewrite Hhv. try apply wrap32_id. lia.
        + reflexivity.
      - split; [lia|]. apply llinv_write; [lia | lia | exact Hl]. }
    destruct (IH _ _ _ _ _ _ HI2 Hz) as (w' & E' & HI').
    exists w'. split; [exact E' | exact HI'].
Qed.

Lemma ll_zero_19 : forall f h l h' l', 0 <= h <= 19 -> 19 - h <= Z.of_nat f ->
  UB.Spec.PngModel.Inflate.ll_zero f h l = (h', l') -> h' = 19.
Proof.
  induction f as [|f IH]; intros h l h' l' Hh Hf Hz; cbn [UB.Spec.PngModel.Inflate.ll_zero] in Hz.
  - injection Hz as <- _. lia.
  - revert Hz. destruct (Z.ltb_spec h 19) as [Lt|Ge]; intros Hz.
    + exact (IH (h + 1) _ h' l' ltac:(lia) ltac:(lia) Hz).
    + injection Hz as <- _. lia.
Qed.

End RtBudS.
Ltac s5_norm2 :=
  autorewrite with s5w s5wbr s5i_mode s5ir_ret s5i_work s5i_next s5i_codes s5i_lenbits s5i_lencode
                   s5i_distcode s5i_have s5i_lens.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** zlib 1.4 LENLENS (inflate.c: [state->lencode = state->distcode = state->next]): the CODES table write sets
    distcode with lencode, on both sides ([UB.Spec.PngModel.Inflate14.inf_LENLENS14] sets [t_distcode] with
      [t_lencode]). *)
Lemma icore_ldtbl14 : forall w q s tbl tc k nx lb wk, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  arr_len tbl = ENOUGH -> tbl_rel tbl tc 0 ENOUGH -> (forall i, code_rng (tc i)) ->
  arr_len wk = NWORK ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_work
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_next
           (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lencode
             (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_distcode
             (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_codes s tbl) (ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn
             k)) (ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn k)) nx) lb) wk))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_codes (UB.Spec.PngModel.Inflate.set_next
          (UB.Spec.PngModel.Inflate.set_lenbits
           (UB.Spec.PngModel.Inflate.set_distcode (UB.Spec.PngModel.Inflate.set_lencode (UB.Spec.PngModel.Inflate.q_st
             q) (UB.Spec.PngModel.Inflate.TRcodes k)) (UB.Spec.PngModel.Inflate.TRcodes k)) lb) nx) tc)).
Proof.
  intros w q s tbl tc k nx lb wk H -> Hl Hr Hg Hwl. icore_unf_in H. icore_unf.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode ubsan_halts.ZlibSpec.zmodel.InflateState.is_last
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_check ubsan_halts.ZlibSpec.zmodel.InflateState.is_total
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_head
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_window ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_length ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_have ubsan_halts.ZlibSpec.zmodel.InflateState.is_next
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens ubsan_halts.ZlibSpec.zmodel.InflateState.is_work
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_was ubsan_halts.ZlibSpec.zmodel.InflateState.is_self_blk
       ubsan_halts.ZlibSpec.zmodel.InflateState.iset_work ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lenbits
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_next ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lencode
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_distcode ubsan_halts.ZlibSpec.zmodel.InflateState.iset_codes].
  rt_cbn. split_hyps. split_goal; first [assumption | reflexivity | exact eq_refl].
Qed.

Lemma ll_ok : forall c w q,
  ctx_rel FL c -> icore w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LENLENS ->
  UB.Spec.PngModel.Inflate.b_have (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
  257 <= UB.Spec.PngModel.Inflate.b_nlen (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)) <= 286 -> 1
    <= UB.Spec.PngModel.Inflate.b_ndist (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)) <= 30 ->
  4 <= UB.Spec.PngModel.Inflate.b_ncode (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)) <= 19 ->
  step_ok (InflateArmsU.arm_LENLENS ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate14.inf_LENLENS14 c q).
Proof.
  intros c w q Hctx Hc Hm Hh0 Hnl Hnd Hnc.
  pose proof (icore_rng _ _ Hc) as Hrng.
  pose proof (icore_retok _ _ Hc) as Hret.
  assert (HI0 : llinv q w (UB.Spec.PngModel.Inflate.b_have (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.b_lens (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.q_br q)).
  { split; [rewrite put_cl_id; exact Hc|]. rewrite Hh0. split; [lia|]. intros i Hi [j [Hj _]]. lia. }
  unfold UB.Spec.PngModel.Inflate14.inf_LENLENS14. cbv zeta.
  destruct (UB.Spec.PngModel.Inflate.ll_go 19 (UB.Spec.PngModel.Inflate.b_ncode (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.b_have (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q)))
              (UB.Spec.PngModel.Inflate.b_lens (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)))
                (UB.Spec.PngModel.Inflate.q_br q)) as [hv ls b|hv ls b] eqn:Hg;
    [|apply step_ok_leave; exact Hret].
  destruct (ll_go_sim q 19 w _ _ _ hv ls b ltac:(lia) HI0 Hg) as (w1 & E1 & HI1).
  destruct (UB.Spec.PngModel.Inflate.ll_zero 19 hv ls) as [hv1 ls1] eqn:Hz.
  destruct (ll_zero_sim q 19 w1 hv ls b hv1 ls1 HI1 Hz) as (w2 & E2 & HI2).
  pose proof HI1 as (_ & Hh1 & _).
  pose proof (ll_zero_19 19 hv ls hv1 ls1 Hh1 ltac:(lia) Hz) as E19.
  pose proof HI2 as (Hc2 & _ & Hl2).
  pose proof (icore_tab _ _ Hc2) as (_ & _ & _ & _ & _ & Hcl2 & Hcr2 & _). unfold put_cl in Hcr2. rt_cbn_in Hcr2.
  pose proof (icore_bld _ _ Hc2) as (_ & _ & _ & _ & _ & Hlr2 & Hwl2).
  unfold put_cl in Hlr2. rt_cbn_in Hlr2.
  assert (Hm2 : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2) =
    UB.Spec.PngModel.Inflate.m_val UB.Spec.PngModel.Inflate.M_LENLENS).
  { rewrite (icore_mode _ _ Hc2). unfold put_cl, UB.Spec.PngModel.Inflate.q_mode. rt_cbn. unfold
    UB.Spec.PngModel.Inflate.q_mode in Hm. rewrite Hm.
    reflexivity. }
  assert (HL7 : forall i, 0 <= i < 19 -> 0 <= ls1 i <= 7).
  { intros i Hi. destruct (order_cover i Hi) as [j [Hj Ej]].
    apply (Hl2 i Hi). exists j. split; [lia | exact Ej]. }
  assert (HLC : forall i, 0 <= i < 19 -> arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)) (0 + i) = ls1 i /\ 0 <= ls1 i <= 15).
  { intros i Hi. rewrite Z.add_0_l. split; [apply Hlr2; unfold NLENS; lia|]. pose proof (HL7 i Hi). lia. }
  unfold InflateArmsU.arm_LENLENS.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ E2). cbv beta.
  rewrite abind_gs. cbv beta.
  (* the CODES table *)
  unfold UB.Spec.PngModel.Inflate.inf_table.
  match goal with |- context [PngModel.Inftrees.it_model ?ty ?l ?n ?r ?t0] =>
    destruct (PngModel.Inftrees.it_model ty l n r t0) as [o|] eqn:Hit; [|exact I] end.
  pose proof (inflate_table_sim ubsan_halts.ZlibSpec.zmodel.InflateState.CODES
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)) ls1 0 19
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2))
                (UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q))) 0
                  7 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_work (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2))
                  o
                ltac:(cbn [ty_max]; lia) ltac:(lia) ltac:(unfold NLENS; lia) HLC
                ltac:(intros _ i Hi; pose proof (HL7 i Hi); lia)
                Hcl2 Hcr2 Hrng ltac:(lia) ltac:(cbn [ItZ.InftreesCoverage.it_room]; unfold ENOUGH; lia)
                Hwl2 ltac:(lia) ltac:(intros; lia) Hit) as SL.
  revert SL.
  destruct (ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table ubsan_halts.ZlibSpec.zmodel.InflateState.CODES
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)) 0 19
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)) 0 7
              (ubsan_halts.ZlibSpec.zmodel.InflateState.is_work (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2))) as
                [[[[ret1 tbl1] nx1] lb1] wk1] eqn:Eit.
  intros SL. cbv beta iota in SL.
  destruct SL as [Er1 SL].
  cbv beta iota zeta.
  rewrite Er1.
  destruct (PngModel.Inftrees.o_ret o =? 0) eqn:Hr0; [|cbn [negb]; apply step_ok_bad; reflexivity].
  apply Z.eqb_eq in Hr0.
  destruct (SL Hr0) as (Elb & Enx & _ & Htl1 & Hwl1 & Htr1 & Hrg1 & TV1).
  rewrite Hr0. cbn [negb].
  rewrite abind_us. cbv beta.
  rewrite abind_ur. cbv beta.
  rewrite abind_us. cbv beta.
  rewrite abind_setmode. cbv beta.
  rewrite Elb, Enx. rewrite Elb in TV1.
  (* into CODELENS *)
  apply cl_ok.
  - exact Hctx.
  - eapply icore_req.
    + eapply (icore_setmode _ _ _ _ UB.Spec.PngModel.Inflate.M_CODELENS).
      * eapply (icore_have _ _ _ _ 0).
        -- eapply icore_ret.
           ++ eapply (icore_ldtbl14 _ _ _ _ (UB.Spec.PngModel.Inflate.codes_wb (UB.Spec.PngModel.Inflate.t_codes
             (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q))) 0 (PngModel.Inftrees.o_tbl o))).
              ** exact Hc2.
              ** reflexivity.
              ** exact Htl1.
              ** exact Htr1.
              ** exact Hrg1.
              ** exact Hwl1.
           ++ reflexivity.
           ++ reflexivity.
        -- reflexivity.
        -- reflexivity.
      * reflexivity.
      * reflexivity.
      * s5_norm2. rewrite Hm2. intros E. cbv in E. discriminate E.
    + (* both sides are q with the new table; first the parts that differ, then the rest at a variable state *)
      assert (Est : forall q0 h l b0,
        UB.Spec.PngModel.Inflate.q_st (put_cl q0 (UB.Spec.PngModel.Inflate.mkClSt h l b0)) =
          UB.Spec.PngModel.Inflate.set_lens (UB.Spec.PngModel.Inflate.set_have (UB.Spec.PngModel.Inflate.q_st q0) h) l)
          by reflexivity.
      assert (Ecd : forall s h l,
        UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.set_lens
          (UB.Spec.PngModel.Inflate.set_have s h) l)) = UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab
          s)) by reflexivity.
      assert (Eq : forall q0 h l b0 s,
        UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_ret
          (UB.Spec.PngModel.Inflate.qset_st (put_cl q0 (UB.Spec.PngModel.Inflate.mkClSt h l b0)) s) 0)
          (UB.Spec.PngModel.Inflate.set_have (UB.Spec.PngModel.Inflate.q_st (UB.Spec.PngModel.Inflate.qset_ret
            (UB.Spec.PngModel.Inflate.qset_st (put_cl q0 (UB.Spec.PngModel.Inflate.mkClSt h l b0)) s) 0)) 0))
            UB.Spec.PngModel.Inflate.M_CODELENS
        = UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_ret
          (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q0 s) b0) 0)
            (UB.Spec.PngModel.Inflate.set_have (UB.Spec.PngModel.Inflate.q_st (UB.Spec.PngModel.Inflate.qset_ret
              (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q0 s) b0) 0)) 0))
              UB.Spec.PngModel.Inflate.M_CODELENS)
        by reflexivity.
      rewrite Est, Ecd. apply Eq.
  - reflexivity.
  - s5_norm2. unfold UB.Spec.PngModel.Inflate.tbl_of. rt_cbn.
    eapply tview_ext; [exact TV1 | |].
    + intros x. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_at. cbv beta iota. s5_norm2. reflexivity.
    + intros x. reflexivity.
  - reflexivity.
  - exact Hnl.
  - exact Hnd.
Qed.

End RtBudS.
