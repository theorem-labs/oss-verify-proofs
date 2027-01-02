(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStTripG — pair D13 ([deflate_stored]), part 2 at ANY flush: one trip of the loop and the loop.

    [DStTrip.st_trip] / [st_loop] at a variable [flush] in place of [Z_FINISH] (J2-M4 at level 0 needs Z_NO_FLUSH).
    The proofs are DStTrip's, with the flush left abstract: the break test and [last] read [flush] the same way on
    both sides once RT's [Base.Z_FINISH] / [Base.Z_NO_FLUSH] are read as S5's [Z_FINISH] / [Z_NO_FLUSH], and nothing
    after the break test depends on which flush it is.  The three phases ([sti_emit], [sti_lcopy], [sti_rdo]) are
    flush-free and come from DStTrip unchanged.

    pc-inflate,            (J2-M4 level 0, L2).  port-small's DStTrip is untouched. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MReadBuf
  Core.Bridge.DMatch.DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  One trip, any flush                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem st_trip_g : forall s t pre_out pre_in mb flush,
  sti s t pre_out pre_in ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush mb in
  let rR := RtDeflate14.dst_step flush mb t in
  snd r5 = fst (fst rR) /\ snd (fst r5) = snd (fst rR)
  /\ sti (fst (fst r5)) (snd rR) pre_out pre_in
  /\ (snd r5 = true -> snd (fst r5) = 0)
  /\ (snd r5 = false -> ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) + 5
    <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s))
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) =
    ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5)))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (snd rR)) = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) <=
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))).
Proof.
  intros s t pre_out pre_in mb flush Si. cbv zeta.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct (rel_view _ _ _ _ Hrel Hc)
    as (_ & _ & _ & _ & _ & Ess & Ebs & _ & Eai & Eao & _ & _ & _ & _ & Ebv).
  rewrite ubsan_halts.Z.RefDeflStored6.deflate_stored_body_eq. unfold RtDeflate14.dst_step. cbv zeta.
  pose proof (hb_range _ Hbv) as HB.
  assert (Eh5 : ubsan_halts.Z.RefDeflStored2.sb_hdr s = hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) by reflexivity.
  rewrite Eh5, <- Ebv, <- Eao. change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)).
  set (h := hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) in *.
  destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) h) as [Hlt|Hge];
    [trip_brk Si|].
  rewrite <- Ess, <- Ebs, <- Eai.
  assert (HV : 0 <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) by (rewrite Eai;
    unfold Chunk.zlen; lia).
  (* B4: the window bytes left are at most 2^16, and this call's input + 2^16 < 2^32 *)
  assert (P15 : 2 ^ 15 = 32768) by reflexivity. assert (P16 : 2 ^ 16 = 65536) by reflexivity.
  try (assert (Pw : 2 ^ w <= 2 ^ 15) by (apply Z.pow_le_mono_r; [lia | destruct (cfg_geom _ _ _ Hc); lia])).
  assert (HLV : ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32) by lia.
  assert (Eleft : ubsan_halts.Z.RefDeflStored2.sb_left s = ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)
    by (unfold ubsan_halts.Z.RefDeflStored2.sb_left; apply wrap32_id; lia).
  assert (Elen : ubsan_halts.Z.RefDeflStored2.sb_len s = RtDeflate14.zmin RtDeflate14.MAX_STORED
                   (RtDeflate14.zmin (ubsan_halts.Z.DeflateState.ds_strstart s -
                     ubsan_halts.Z.DeflateState.ds_block_start s + ubsan_halts.Z.DeflateState.cs_avail_in
                     (ubsan_halts.Z.DeflateState.ds_strm s))
                            (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h))).
  { unfold ubsan_halts.Z.RefDeflStored2.sb_len, ubsan_halts.Z.RefDeflStored2.sb_len1. cbv zeta. rewrite Eleft, Eh5.
    rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
      ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
    apply min3_eq. }
  unfold ubsan_halts.Z.RefDeflStored2.sb_brk, ubsan_halts.Z.RefDeflStored6.st_emit1,
    ubsan_halts.Z.RefDeflStored6.sb_lastv. rewrite !Elen, !Eleft.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
  change Base.Z_FINISH with Z_FINISH. change Base.Z_NO_FLUSH with Z_NO_FLUSH.
  destruct (zmin_facts (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
              (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h) ltac:(lia)
                ltac:(lia)) as (LN1 & LN2 & LN3).
  remember (RtDeflate14.zmin RtDeflate14.MAX_STORED
              (RtDeflate14.zmin (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                + ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
                       (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h))) as LEN
                         eqn:HLEN.
  match goal with |- context [if ?c then (true, 0, t) else _] => destruct c end; [trip_brk Si|].
  remember (if (flush =? Z_FINISH) && (LEN =? ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s + ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))
            then 1 else 0) as LAST eqn:HLAST.
  destruct (sti_emit s t pre_out pre_in LAST LEN Si Hge) as (S1 & G1 & A1 & I1 & N1 & V1).
  revert S1 G1 A1 I1 N1 V1.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.RefDeflStored2.sb_patch
    (ubsan_halts.Z.Trees.tr_stored_block s None 0 LAST) LEN)) as x3.
  generalize (RtDeflate14.flush_pending
                (RtDeflate14.setD_ts (PngModel.Trees.set_bw
                   {| ZBitsOut.bw_out := RtDeflate14.patch_len4 LEN (ZBitsOut.bw_out (PngModel.Trees.ts_bw
                     (PngModel.Trees.tr_stored_block [] 0 LAST (RtDeflate14.d_ts t))));
                      ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw (PngModel.Trees.tr_stored_block [] 0 LAST
                        (RtDeflate14.d_ts t)));
                      ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw (PngModel.Trees.tr_stored_block [] 0
                        LAST (RtDeflate14.d_ts t))) |}
                   (PngModel.Trees.tr_stored_block [] 0 LAST (RtDeflate14.d_ts t))) t)) as t1.
  intros t1 x3 S1 G1 A1 I1 N1 V1.
  unfold ubsan_halts.Z.RefDeflStored6.st_copy, ubsan_halts.Z.RefDeflStored2.lc_len, RtDeflate14.zmin.
  destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) 0) as
    [L0|L0]; cbn [negb fst snd].
  - destruct (Z.eqb_spec LEN 0) as [E0|E0].
    + replace (ubsan_halts.Z.RefDeflStored6.st_rdo x3 LEN) with x3 by (unfold ubsan_halts.Z.RefDeflStored6.st_rdo;
      rewrite E0; reflexivity).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S1|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [exact I1|].
      split; [lia|]. split; [rewrite G1; exact (eq_sym Ess)|lia].
    + destruct (sti_rdo x3 t1 pre_out pre_in LEN S1 ltac:(lia) ltac:(lia)) as (S2 & Gr & A2 & I2 & N2 & M2).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S2|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gr, G1; exact (eq_sym Ess)|lia].
  - assert (HK : 0 <= (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
    then LEN
                       else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) <=
                         LEN
                 /\ (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                   then LEN
                     else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) <=
                       ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                 /\ (LEN - (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s -
                   ubsan_halts.Z.DeflateState.ds_block_start s then LEN
                            else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)
                              = 0
                     \/ LEN - (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s -
                       ubsan_halts.Z.DeflateState.ds_block_start s then LEN
                               else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start
                                 s) <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))).
    { destruct (Z.ltb_spec LEN (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start
      s)); lia. }
    remember (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s then LEN
              else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) as K eqn:EK.
    destruct (sti_lcopy x3 t1 pre_out pre_in K S1 ltac:(rewrite G1, <- Ess, <- Ebs; lia) ltac:(lia))
      as (S2 & Gs & _ & A2 & I2 & N2 & V2).
    revert S2 Gs A2 I2 N2 V2.
    generalize (ubsan_halts.Z.RefDeflStored4.st_lcopy x3 K) as x4.
    generalize (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t1) + K)
      (RtDeflate14.d_ls t1))
                  (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t1)
                                              ++ RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t1))
                                                (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t1)) K)
                                   (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t1) - K)
                                      (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) + K)
                                        (RtDeflate14.d_strm t1)))) t1)) as t2.
    intros t2 x4 S2 Gs A2 I2 N2 V2.
    destruct (Z.eqb_spec (LEN - K) 0) as [E0|E0].
    + replace (ubsan_halts.Z.RefDeflStored6.st_rdo x4 (LEN - K)) with x4 by (unfold ubsan_halts.Z.RefDeflStored6.st_rdo;
      rewrite E0; reflexivity).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S2|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gs, G1; exact (eq_sym Ess)|lia].
    + destruct (sti_rdo x4 t2 pre_out pre_in (LEN - K) S2 ltac:(lia) ltac:(lia)) as (S3 & Gr & A3 & I3 & N3 & M3).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S3|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gr, Gs, G1; exact (eq_sym Ess)|lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The loop, any flush                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem st_loop_g : forall f5 fR s t pre_out pre_in mb flush,
  sti s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat f5 ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat fR ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_loop f5 s flush mb in
  let rR := RtDeflate14.dst_loop fR flush mb t in
  snd r5 = fst rR /\ sti (fst r5) (snd rR) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst r5)) =
    ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5)) +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (snd rR)) = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) <=
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5)).
Proof.
  induction f5 as [|f IH]; intros fR s t pre_out pre_in mb flush Si H5 HR; cbv zeta.
  - pose proof (si_aout _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
  - destruct fR as [|g].
    + pose proof (si_aout _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
      (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
    + rewrite ubsan_halts.Z.RefDeflStored6.sloop_S. cbn [RtDeflate14.dst_loop].
      pose proof (st_trip_g s t pre_out pre_in mb flush Si) as T. cbv zeta in T.
      destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush mb) as [[s1 last] broke].
      destruct (RtDeflate14.dst_step flush mb t) as [[brokeR lastR] t1].
      cbn [fst snd] in T. destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9). subst brokeR lastR.
      destruct broke.
      * cbn [fst snd]. rewrite (T4 eq_refl).
        split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
        split; [exact T8|exact T9].
      * specialize (T5 eq_refl). pose proof (si_aout _ _ _ _ T3) as Ha1.
        destruct (Z.eqb_spec last 0) as [L0|L0]; cbn [fst snd].
        -- destruct (IH g s1 t1 pre_out pre_in mb flush T3 ltac:(lia) ltac:(lia)) as (U1 & U2 & U3 & U4 & U5 & U6).
           split; [exact U1|]. split; [exact U2|]. split; [congruence|]. split; [lia|].
           split; [congruence|lia].
        -- split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
           split; [exact T8|exact T9].
Qed.
Theorem st_trip_g_w : forall w m s t pre_out pre_in mb flush,
  (sti_g w m) s t pre_out pre_in ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush mb in
  let rR := RtDeflate14.dst_step flush mb t in
  snd r5 = fst (fst rR) /\ snd (fst r5) = snd (fst rR)
  /\ (sti_g w m) (fst (fst r5)) (snd rR) pre_out pre_in
  /\ (snd r5 = true -> snd (fst r5) = 0)
  /\ (snd r5 = false -> ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) + 5
    <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s))
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) =
    ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))) +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5)))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (snd rR)) = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) <=
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (fst r5))).
Proof.
  intros w m s t pre_out pre_in mb flush Si. cbv zeta.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc)
    as (_ & _ & _ & _ & _ & Ess & Ebs & _ & Eai & Eao & _ & _ & _ & _ & Ebv).
  rewrite ubsan_halts.Z.RefDeflStored6.deflate_stored_body_eq. unfold RtDeflate14.dst_step. cbv zeta.
  pose proof (hb_range _ Hbv) as HB.
  assert (Eh5 : ubsan_halts.Z.RefDeflStored2.sb_hdr s = hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) by reflexivity.
  rewrite Eh5, <- Ebv, <- Eao. change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)).
  set (h := hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) in *.
  destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) h) as [Hlt|Hge];
    [trip_brk Si|].
  rewrite <- Ess, <- Ebs, <- Eai.
  assert (HV : 0 <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) by (rewrite Eai;
    unfold Chunk.zlen; lia).
  (* B4: the window bytes left are at most 2^16, and this call's input + 2^16 < 2^32 *)
  assert (P15 : 2 ^ 15 = 32768) by reflexivity. assert (P16 : 2 ^ 16 = 65536) by reflexivity.
  try (assert (Pw : 2 ^ w <= 2 ^ 15) by (apply Z.pow_le_mono_r; [lia | destruct (cfg_geom _ _ _ Hc); lia])).
  assert (HLV : ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32) by lia.
  assert (Eleft : ubsan_halts.Z.RefDeflStored2.sb_left s = ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)
    by (unfold ubsan_halts.Z.RefDeflStored2.sb_left; apply wrap32_id; lia).
  assert (Elen : ubsan_halts.Z.RefDeflStored2.sb_len s = RtDeflate14.zmin RtDeflate14.MAX_STORED
                   (RtDeflate14.zmin (ubsan_halts.Z.DeflateState.ds_strstart s -
                     ubsan_halts.Z.DeflateState.ds_block_start s + ubsan_halts.Z.DeflateState.cs_avail_in
                     (ubsan_halts.Z.DeflateState.ds_strm s))
                            (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h))).
  { unfold ubsan_halts.Z.RefDeflStored2.sb_len, ubsan_halts.Z.RefDeflStored2.sb_len1. cbv zeta. rewrite Eleft, Eh5.
    rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
      ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
    apply min3_eq. }
  unfold ubsan_halts.Z.RefDeflStored2.sb_brk, ubsan_halts.Z.RefDeflStored6.st_emit1,
    ubsan_halts.Z.RefDeflStored6.sb_lastv. rewrite !Elen, !Eleft.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
  change Base.Z_FINISH with Z_FINISH. change Base.Z_NO_FLUSH with Z_NO_FLUSH.
  destruct (zmin_facts (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
              (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h) ltac:(lia)
                ltac:(lia)) as (LN1 & LN2 & LN3).
  remember (RtDeflate14.zmin RtDeflate14.MAX_STORED
              (RtDeflate14.zmin (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                + ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
                       (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - h))) as LEN
                         eqn:HLEN.
  match goal with |- context [if ?c then (true, 0, t) else _] => destruct c end; [trip_brk Si|].
  remember (if (flush =? Z_FINISH) && (LEN =? ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s + ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))
            then 1 else 0) as LAST eqn:HLAST.
  destruct ((sti_emit_w w m) s t pre_out pre_in LAST LEN Si Hge) as (S1 & G1 & A1 & I1 & N1 & V1).
  revert S1 G1 A1 I1 N1 V1.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.RefDeflStored2.sb_patch
    (ubsan_halts.Z.Trees.tr_stored_block s None 0 LAST) LEN)) as x3.
  generalize (RtDeflate14.flush_pending
                (RtDeflate14.setD_ts (PngModel.Trees.set_bw
                   {| ZBitsOut.bw_out := RtDeflate14.patch_len4 LEN (ZBitsOut.bw_out (PngModel.Trees.ts_bw
                     (PngModel.Trees.tr_stored_block [] 0 LAST (RtDeflate14.d_ts t))));
                      ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw (PngModel.Trees.tr_stored_block [] 0 LAST
                        (RtDeflate14.d_ts t)));
                      ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw (PngModel.Trees.tr_stored_block [] 0
                        LAST (RtDeflate14.d_ts t))) |}
                   (PngModel.Trees.tr_stored_block [] 0 LAST (RtDeflate14.d_ts t))) t)) as t1.
  intros t1 x3 S1 G1 A1 I1 N1 V1.
  unfold ubsan_halts.Z.RefDeflStored6.st_copy, ubsan_halts.Z.RefDeflStored2.lc_len, RtDeflate14.zmin.
  destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) 0) as
    [L0|L0]; cbn [negb fst snd].
  - destruct (Z.eqb_spec LEN 0) as [E0|E0].
    + replace (ubsan_halts.Z.RefDeflStored6.st_rdo x3 LEN) with x3 by (unfold ubsan_halts.Z.RefDeflStored6.st_rdo;
      rewrite E0; reflexivity).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S1|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [exact I1|].
      split; [lia|]. split; [rewrite G1; exact (eq_sym Ess)|lia].
    + destruct ((sti_rdo_w w m) x3 t1 pre_out pre_in LEN S1 ltac:(lia) ltac:(lia)) as (S2 & Gr & A2 & I2 & N2 & M2).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S2|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gr, G1; exact (eq_sym Ess)|lia].
  - assert (HK : 0 <= (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
    then LEN
                       else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) <=
                         LEN
                 /\ (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                   then LEN
                     else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) <=
                       ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s
                 /\ (LEN - (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s -
                   ubsan_halts.Z.DeflateState.ds_block_start s then LEN
                            else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)
                              = 0
                     \/ LEN - (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s -
                       ubsan_halts.Z.DeflateState.ds_block_start s then LEN
                               else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start
                                 s) <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))).
    { destruct (Z.ltb_spec LEN (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start
      s)); lia. }
    remember (if LEN <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s then LEN
              else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) as K eqn:EK.
    destruct ((sti_lcopy_w w m) x3 t1 pre_out pre_in K S1 ltac:(rewrite G1, <- Ess, <- Ebs; lia) ltac:(lia))
      as (S2 & Gs & _ & A2 & I2 & N2 & V2).
    revert S2 Gs A2 I2 N2 V2.
    generalize (ubsan_halts.Z.RefDeflStored4.st_lcopy x3 K) as x4.
    generalize (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t1) + K)
      (RtDeflate14.d_ls t1))
                  (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t1)
                                              ++ RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t1))
                                                (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t1)) K)
                                   (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t1) - K)
                                      (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) + K)
                                        (RtDeflate14.d_strm t1)))) t1)) as t2.
    intros t2 x4 S2 Gs A2 I2 N2 V2.
    destruct (Z.eqb_spec (LEN - K) 0) as [E0|E0].
    + replace (ubsan_halts.Z.RefDeflStored6.st_rdo x4 (LEN - K)) with x4 by (unfold ubsan_halts.Z.RefDeflStored6.st_rdo;
      rewrite E0; reflexivity).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S2|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gs, G1; exact (eq_sym Ess)|lia].
    + destruct ((sti_rdo_w w m) x4 t2 pre_out pre_in (LEN - K) S2 ltac:(lia) ltac:(lia)) as (S3 & Gr & A3 & I3 & N3 & M3).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S3|].
      split; [intros Hf; discriminate Hf|]. split; [intros _; lia|]. split; [congruence|].
      split; [lia|]. split; [rewrite Gr, Gs, G1; exact (eq_sym Ess)|lia].
Qed.
Theorem st_loop_g_w : forall w m f5 fR s t pre_out pre_in mb flush,
  (sti_g w m) s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat f5 ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat fR ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_loop f5 s flush mb in
  let rR := RtDeflate14.dst_loop fR flush mb t in
  snd r5 = fst rR /\ (sti_g w m) (fst r5) (snd rR) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst r5)) =
    ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5)) +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (snd rR)) = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) <=
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst r5)).
Proof.
  induction f5 as [|f IH]; intros fR s t pre_out pre_in mb flush Si H5 HR; cbv zeta.
  - pose proof ((si_aout_g w m) _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
  - destruct fR as [|g].
    + pose proof ((si_aout_g w m) _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
      (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
    + rewrite ubsan_halts.Z.RefDeflStored6.sloop_S. cbn [RtDeflate14.dst_loop].
      pose proof ((st_trip_g_w w m) s t pre_out pre_in mb flush Si) as T. cbv zeta in T.
      destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush mb) as [[s1 last] broke].
      destruct (RtDeflate14.dst_step flush mb t) as [[brokeR lastR] t1].
      cbn [fst snd] in T. destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9). subst brokeR lastR.
      destruct broke.
      * cbn [fst snd]. rewrite (T4 eq_refl).
        split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
        split; [exact T8|exact T9].
      * specialize (T5 eq_refl). pose proof ((si_aout_g w m) _ _ _ _ T3) as Ha1.
        destruct (Z.eqb_spec last 0) as [L0|L0]; cbn [fst snd].
        -- destruct (IH g s1 t1 pre_out pre_in mb flush T3 ltac:(lia) ltac:(lia)) as (U1 & U2 & U3 & U4 & U5 & U6).
           split; [exact U1|]. split; [exact U2|]. split; [congruence|]. split; [lia|].
           split; [congruence|lia].
        -- split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
           split; [exact T8|exact T9].
Qed.
