(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStoredL0B — J2-M4 at level 0, the marker flushes, part 1: deflate_stored's pair with the queue at
      its block_done exit (            ,           ;           s2, the level-0 flush gap)

    [st_deflate_stored_l0bd_w]: [DStoredL0.st_deflate_stored_l0g_w] (any flush, any window / memory level) with one
    more conjunct: when RT's deflate_stored answers block_done, the stored pair's invariant [DStKit.sti_g] holds of
    the result (so the queue is empty).  deflate()'s marker arm at level 0 (Bridge.IRelCallL0M) writes after
    block_done and needs that.  The proof is DStoredL0's text (made by                 ), the new conjunct closed at
    its three exits; J2Top.S5L0a's [st_l0bd] is the same step at window 15 / memory level 8 (          ).
    [rt_final_nbd]: the last-block tail never answers block_done.
    NEW; additive.  Pure Gallina, image-INDEPENDENT; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTripG
  Core.Bridge.DEmit.DStTailG Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DSt5L0 Core.Bridge.DEmit.DStEm0
  Core.Bridge.DEmit.DStoredL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma rt_final_nbd : forall g flush t, fst (rt_tail_final_g g flush t) <> RtDeflate14.BlockDone.
Proof.
  intros g flush t. unfold rt_tail_final_g. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; discriminate.
Qed.

Theorem st_deflate_stored_l0bd_w : forall w m s t pre_out pre_in flush,
  (sti_g w m) s t pre_out pre_in -> rp t -> em_core_b0_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = fst (RtDeflate14.deflate_stored flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ fr t (snd (RtDeflate14.deflate_stored flush t)) /\ rp (snd (RtDeflate14.deflate_stored flush t))
  /\ (sti_rt_w w m) (snd (RtDeflate14.deflate_stored flush t))
  /\ em_core_b0_w (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = 0)
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.BlockDone ->
      (sti_g w m) (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t))
        pre_out pre_in).
Proof.
  intros w m s t pre_out pre_in flush Si Hr He.
  spow.
  assert (Q0 : q5 s s).
  { split; [reflexivity|]. destruct He as [_ [[C0 _] _] _ _].
    split; [exact (ecw_pbb _ C0) | exact (ecw_bib _ C0)]. }
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (Ews & Epbs & _ & _ & _ & _ & _ & _ & Eai & Eao & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  pose proof Hrel as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & _).
  pose proof ((cfg_w_size _ _) _ Hc) as Cws. pose proof ((cfg_pbs _ _) _ Hc) as Cpbs.
  rewrite ubsan_halts.Z.RefDeflStored6.deflate_stored_eq1.
  unfold RtDeflate14.deflate_stored. cbv zeta.
  (* B1: min_block = MIN (pending_buf_size - 5) w_size stays symbolic (MBK); at (15, 8) it was 32768 *)
  assert (MBKb : 0 <= RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w) < 2 ^ 32).
  { unfold RtDeflate14.zmin. destruct (Z.ltb_spec (2 ^ w) (2 ^ (m + 6) * 4 - 5)); lia. }
  replace (wrap32 (ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_pending_buf_size s - 5)
    (ubsan_halts.Z.DeflateState.ds_w_size s)))
    with (RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w))
    by (rewrite Epbs, Ews; change (ubsan_halts.Z.DeflateBlk.MIN (2 ^ (m + 6) * 4 - 5) (2 ^ w)) with (RtDeflate14.zmin (2
      ^ (m + 6) * 4 - 5) (2 ^ w));
        rewrite wrap32_id by lia; reflexivity).
  rewrite Cpbs, Cws.
  remember (RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w)) as MBK eqn:EMBK.
  pose proof ((st_loop_g_w w m) (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    s) + 1))
                (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) s t pre_out pre_in MBK flush Si
                ltac:(lia) ltac:(rewrite <- Eao; lia)) as L.
  pose proof (rt_loop_same (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) flush MBK t) as LS.
  pose proof (q5_loop (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 1)) s
    s flush MBK Q0) as QL.
  cbv zeta in L. revert L LS QL.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_loop (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) + 1)) s flush MBK)
    as [s1 last].
  destruct (RtDeflate14.dst_loop (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) flush MBK t) as
    [last0 t1].
  cbn [fst snd]. intros (L1 & L2 & L3 & L4 & L5 & L6) LS QL. subst last0.
  rewrite ubsan_halts.Z.RefDeflStored6.post_loop_eq.
  pose proof ((si_rel_g w m) _ _ _ _ L2) as Hrel1.
  destruct ((rel_view_g w m) _ _ _ _ Hrel1 ((si_cfg_g w m) _ _ _ _ L2)) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel1) as D1.
  assert (Z1 : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Z2 : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) by (unfold Chunk.zlen; lia).
  assert (Z3 : 0 <= Chunk.zlen pre_in) by (unfold Chunk.zlen; lia).
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) -
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s1))) by lia.
  rewrite Eai, Eai1.
  pose proof ((pair_wupd_w w m) s1 t1 pre_out pre_in
                (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen (RtDeflate14.zs_in
                  (RtDeflate14.d_strm t1))) (RtDeflate14.d_cfg t)
                L2 Cws ltac:(lia) ltac:(lia)) as W.
  pose proof ((pair_hw_w w m) _ _ _ _ W) as H.
  (* RT: the loop, the window update, high_water *)
  pose proof (same_rp _ _ LS Hr) as R1. pose proof (same_fr _ _ LS) as F1.
  assert (Ec1 : RtDeflate14.d_cfg t1 = RtDeflate14.d_cfg t) by (destruct F1 as (E & _); exact E).
  destruct ((rt_wupd_rp_w w) (RtDeflate14.d_cfg t) (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen
    (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) t1
              Ec1 R1 Cws ((si_wsz_g w m) _ _ _ _ L2) ltac:(lia)) as (FW & RW).
  destruct (rt_hw_rp _ RW) as (FH & RH).
  pose proof (fr_trans _ _ _ F1 (fr_trans _ _ _ FW FH)) as F3.
  pose proof (q5_hw _ _ (q5_wupd _ _ (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen
    (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) QL))
    as Q3.
  revert H FH RH F3 Q3.
  generalize (RtDeflate14.dst_highwater
                (RtDeflate14.dst_win_update (RtDeflate14.d_cfg t) (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))
                  - Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)))
                   t1)) as t3.
  generalize (ubsan_halts.Z.RefDeflStored5.hw_st (ubsan_halts.Z.RefDeflStored6.st_wupd s1 (Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t)) - Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)))))
    as s3.
  intros s3 t3 H FH RH F3 Q3.
  assert (Ec3 : RtDeflate14.d_cfg t3 = RtDeflate14.d_cfg t) by (destruct F3 as (E & _); exact E).
  destruct (Z.eqb_spec last 0) as [E0|E0].
  2:{ rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq.
      replace (negb (last =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
      cbn [fst snd bs_of].
      split; [reflexivity|]. split; [exact ((si_rel_g w m) _ _ _ _ H)|]. split; [exact ((sti_post_ok_w w m) _ _ _ _ H)|].
      split; [exact F3|]. split; [exact RH|]. split; [exact ((sti_sti_rt_w w m) _ _ _ _ H)|].
      destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ H) ((si_cfg_g w m) _ _ _ _ H)) as (_ & _ & Epl3 & _).
      split; [| split; [intros _; exact ((si_pend_g w m) _ _ _ _ H) | intros E; discriminate E]].
      apply (em_core_b0_of_g s s3 He Q3 ((si_biv_g w m) _ _ _ _ H)).
      all: pose proof ((si_pend_g w m) _ _ _ _ H); pose proof ((si_pout_g w m) _ _ _ _ H); pose proof ((si_tout_g w m) _ _ _ _ H);
           pose proof ((si_aout_g w m) _ _ _ _ H); pose proof ((si_room_g w m) _ _ _ _ H); lia. }
  subst last. cbn [negb Z.eqb].
  (* the tail, at DStTailG's seams; first the block_done exit (a flush other than Z_NO_FLUSH / Z_FINISH, the input
     used up, strstart = block_start) *)
  rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq. cbn [negb Z.eqb].
  rewrite ((bd_cond_eq_w w m) s3 t3 pre_out pre_in flush H).
  destruct (rt_bd_cond flush t3) eqn:Ebd.
  { rewrite (rt_tail_bd (RtDeflate14.d_cfg t) t3 flush Ebd).
    cbn [fst snd bs_of].
    split; [reflexivity|]. split; [exact ((si_rel_g w m) _ _ _ _ H)|]. split; [exact ((sti_post_ok_w w m) _ _ _ _ H)|].
    split; [exact F3|]. split; [exact RH|]. split; [exact ((sti_sti_rt_w w m) _ _ _ _ H)|].
    destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ H) ((si_cfg_g w m) _ _ _ _ H)) as (_ & _ & Epl3 & _).
    split; [| split; [intros E; discriminate E | intros _; exact H]].
    apply (em_core_b0_of_g s s3 He Q3 ((si_biv_g w m) _ _ _ _ H)).
    all: pose proof ((si_pend_g w m) _ _ _ _ H); pose proof ((si_pout_g w m) _ _ _ _ H); pose proof ((si_tout_g w m) _ _ _ _ H);
         pose proof ((si_aout_g w m) _ _ _ _ H); pose proof ((si_room_g w m) _ _ _ _ H); lia. }
  rewrite (rt_tail_eq_g2 (RtDeflate14.d_cfg t) t3 flush Ebd).
  destruct ((pair_t_slide_w w m) s3 t3 pre_out pre_in (RtDeflate14.d_cfg t) H Hc) as (S4 & H4e & H4s).
  destruct ((rt_slide_rp_w w) (RtDeflate14.d_cfg t) t3 Ec3 RH Cws ((si_wsz_g w m) _ _ _ _ H) (proj2 ((si_bs_g w m) _ _ _
    _ H))) as (FS & RS).
  pose proof (q5_slide3 _ _ (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s3 -
    ubsan_halts.Z.DeflateState.ds_strstart s3)) Q3) as Q4.
  revert S4 H4e FS RS Q4.
  destruct (ubsan_halts.Z.RefDeflStored6.st_slide3 s3 (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s3 -
    ubsan_halts.Z.DeflateState.ds_strstart s3))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e FS RS Q4.
  rewrite ubsan_halts.Z.RefDeflStored6.post_slide_eq. subst h4.
  pose proof ((si_ss_g w m) _ _ _ _ S4) as Hss4.
  pose proof ((pair_t_fill_w w m) s4 (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) pre_out pre_in (RtDeflate14.d_cfg t)
                (snd (rt_t_slide (RtDeflate14.d_cfg t) t3)) S4 Hc ltac:(lia) ltac:(lia)) as S5'.
  pose proof (fr_trans _ _ _ F3 FS) as F4.
  assert (Ec4 : RtDeflate14.d_cfg (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) = RtDeflate14.d_cfg t) by (destruct F4 as
    (E & _); exact E).
  destruct ((rt_fill_rp_w w) (RtDeflate14.d_cfg t) (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) (snd (rt_t_slide
    (RtDeflate14.d_cfg t) t3))
              Ec4 RS Cws ltac:(lia) ltac:(rewrite ((si_wsz_g w m) _ _ _ _ S4); lia)) as (FF & RF).
  pose proof ((pair_hw_w w m) _ _ _ _ S5') as S6.
  destruct (rt_hw_rp _ RF) as (FH2 & RH2).
  pose proof (fr_trans _ _ _ F4 (fr_trans _ _ _ FF FH2)) as F6.
  destruct ((pair_final_g_w w m) _ _ _ _ (RtDeflate14.d_cfg t) flush S6 Hc) as (P1 & P2 & P3).
  pose proof (rt_final_same (RtDeflate14.d_cfg t) flush
                (RtDeflate14.dst_highwater (rt_t_fill (RtDeflate14.d_cfg t) (fst (rt_t_slide (RtDeflate14.d_cfg t) t3))
                                    (snd (rt_t_slide (RtDeflate14.d_cfg t) t3))))) as FS7.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [exact (fr_trans _ _ _ F6 (same_fr _ _ FS7))|].
  split; [exact (same_rp _ _ FS7 RH2)|].
  destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ S6) ((si_cfg_g w m) _ _ _ _ S6))
    as (Ews6 & Epbs6 & _ & _ & _ & Ess6 & Ebs6 & _ & _ & _ & _ & _ & _ & _ & Ebv6).
  split.
  { apply (rt_final_sti_rt_w w m); [exact ((sti_sti_rt_w w m) _ _ _ _ S6) | | exact ((cfg_pbs _ _) _ Hc)].
    rewrite <- Ebv6. exact ((si_biv_g w m) _ _ _ _ S6). }
  (* S5: q5 through the slide, the refill, high_water and the last block, then em_core_b0_w *)
  pose proof (q5_hw _ _ (q5_fillw _ _ (ubsan_halts.Z.RefDeflStored5.fmin (snd (rt_t_slide (RtDeflate14.d_cfg t) t3))
                                         (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
                                           s4))) Q4)) as Q6.
  pose proof ((si_bs_g w m) _ _ _ _ S6) as Bs6. pose proof ((si_ss_g w m) _ _ _ _ S6) as Ss6.
  rewrite <- Ebs6, <- Ess6 in Bs6. rewrite <- Ess6 in Ss6.
  pose proof ((si_biv_g w m) _ _ _ _ S6) as Bv6. pose proof (hb_range _ Bv6) as HB6.
  (* B1: q5_final takes any non-negative budget; t_have = MIN (PB - h) MAX_STORED is one *)
  assert (Th6 : 0 <= ubsan_halts.Z.RefDeflStored5.t_have (ubsan_halts.Z.RefDeflStored5.hw_st
    (ubsan_halts.Z.RefDeflStored6.st_fillw s4 (ubsan_halts.Z.RefDeflStored5.fmin (snd (rt_t_slide (RtDeflate14.d_cfg t)
    t3))
                                                          (ubsan_halts.Z.DeflateState.cs_avail_in
                                                            (ubsan_halts.Z.DeflateState.ds_strm s4)))))).
  { unfold ubsan_halts.Z.RefDeflStored5.t_have, ubsan_halts.Z.DeflateBlk.MIN, ubsan_halts.Z.DeflateState.MAX_STORED.
    rewrite Epbs6.
    match goal with |- context [Z.shiftr (?b + 42) 3] => change (Z.shiftr (b + 42) 3) with (hb b) end.
    match goal with |- context [hb ?b] => destruct (Z.ltb_spec 65535 (2 ^ (m + 6) * 4 - hb b)); lia end. }
  pose proof (q5_final _ _ flush _ Q6 eq_refl Th6 Bs6 ltac:(lia)
                (fun j Hj => (s5_win_bytes_w w m) _ _ _ _ S6 j ltac:(lia))) as QF.
  destruct ((post5_final_w w m) _ _ _ _ flush S6) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & _).
  split; [exact (em_core_b0_of_g s _ He QF B1 B2 B3 B4 B5 B6 B7 B8)|].
  split; [intros E; exfalso; exact (rt_final_nfd _ _ _ E) | intros E; exfalso; exact (rt_final_nbd _ _ _ E)].
Qed.
