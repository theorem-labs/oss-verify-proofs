(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStTrip — pair D13 ([deflate_stored]), part 2: one trip of the loop at [Z_FINISH].

    S5's [deflate_stored_body] (split by its own [RefDeflStored6] as
    header check, break test, [st_emit1], [st_copy], [st_rdo]) against RT's
    [dst_step]: the same break flag and [last], [sti] kept, and a trip that
    does not break spends at least the five header bytes of output (the
    measure the loop file aligns the two fuels with).

    The three phases each keep [sti]:
    - [sti_emit]: the empty stored block, its patched length bytes, the flush;
    - [sti_lcopy]: the bytes still in the window go straight to the output;
    - [sti_rdo]: the rest is read from the input straight to the output
      (group M's [dm_read_buf_next_out]).

    Ownership: port-small (group D,                         ).  Reviewer: pc-deflate. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MReadBuf
  Core.Bridge.DMatch.DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Small facts                                                           *)
(* ------------------------------------------------------------------------- *)

Lemma fin_eq_rt : (Z_FINISH =? Base.Z_FINISH) = true. Proof. reflexivity. Qed.
Lemma fin_nf_rt : (Z_FINISH =? Base.Z_NO_FLUSH) = false. Proof. reflexivity. Qed.
Lemma fin_eq_s5 : (Z_FINISH =? Z_FINISH) = true. Proof. reflexivity. Qed.
Lemma fin_nf_s5 : (Z_FINISH =? Z_NO_FLUSH) = false. Proof. reflexivity. Qed.

Lemma zlen_done_rel : forall s t po pi, dst_rel s t po pi ->
  Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) = Chunk.zlen pi + ubsan_halts.Z.DeflateState.cs_next_in
    (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros s t po pi (_ & _ & _ & _ & _ & H). unfold strm_rel in H. cbv zeta in H.
  destruct H as (Hni & _ & _ & _ & _ & Hd & _). rewrite Hd.
  change Chunk.zlen with (@zlength Z). rewrite zlength_app, arr_slice_length. lia.
Qed.

(** Case on every [a <? b] of the goal, innermost first (a comparison whose
    sides hold an [if] waits until those are resolved). *)
Ltac ltb_cases :=
  repeat match goal with
  | |- context [?a <? ?b] =>
      lazymatch a with context [if _ then _ else _] => fail | _ =>
      lazymatch b with context [if _ then _ else _] => fail | _ =>
        destruct (Z.ltb_spec a b); cbv beta iota end end
  end.

Lemma min3_eq : forall X H,
  (if H <? (if X <? 65535 then X else 65535) then H else (if X <? 65535 then X else 65535))
  = RtDeflate14.zmin RtDeflate14.MAX_STORED (RtDeflate14.zmin X H).
Proof. intros X H. unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. ltb_cases; lia. Qed.

Lemma zmin_facts : forall X H, 0 <= X -> 0 <= H ->
  0 <= RtDeflate14.zmin RtDeflate14.MAX_STORED (RtDeflate14.zmin X H) <= 65535
  /\ RtDeflate14.zmin RtDeflate14.MAX_STORED (RtDeflate14.zmin X H) <= X /\ RtDeflate14.zmin RtDeflate14.MAX_STORED
    (RtDeflate14.zmin X H) <= H.
Proof.
  intros X H HX HH. unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. ltb_cases; lia.
Qed.

Lemma rt_counters_eq : forall t st o n,
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.setD_strm
    (RtDeflate14.setZ_out o st) t)) - n)
                  (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm (RtDeflate14.setD_strm
                    (RtDeflate14.setZ_out o st) t)) + n)
                     (RtDeflate14.d_strm (RtDeflate14.setD_strm (RtDeflate14.setZ_out o st) t))))
               (RtDeflate14.setD_strm (RtDeflate14.setZ_out o st) t)
  = RtDeflate14.setD_strm (RtDeflate14.setZ_out o (RtDeflate14.setZ_availout (RtDeflate14.zs_availout st - n)
                                  (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout st + n) st))) t.
Proof. intros t st o n. destruct t, st. reflexivity. Qed.

Ltac rt_view :=
  cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.d_ts
    RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls RtDeflate14.setD_strm
       RtDeflate14.setD_ts RtDeflate14.setL_blockstart RtDeflate14.ls_windowsize RtDeflate14.ls_blockstart
         RtDeflate14.ls_strstart RtDeflate14.ls_window
       RtDeflate14.ls_insert RtDeflate14.ls_highwater RtDeflate14.setZ_out RtDeflate14.setZ_availout
         RtDeflate14.setZ_totalout RtDeflate14.zs_done RtDeflate14.zs_in
       RtDeflate14.zs_totalin].
Ltac rt_view_in H :=
  cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.d_ts
    RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls RtDeflate14.setD_strm
       RtDeflate14.setD_ts RtDeflate14.setL_blockstart RtDeflate14.ls_windowsize RtDeflate14.ls_blockstart
         RtDeflate14.ls_strstart RtDeflate14.ls_window
       RtDeflate14.ls_insert RtDeflate14.ls_highwater RtDeflate14.setZ_out RtDeflate14.setZ_availout
         RtDeflate14.setZ_totalout RtDeflate14.zs_done RtDeflate14.zs_in
       RtDeflate14.zs_totalin] in H.

(* ------------------------------------------------------------------------- *)
(* 2.  The three phases                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma sti_emit_w : forall w m s t pre_out pre_in last len,
  (sti_g w m) s t pre_out pre_in -> hb (ubsan_halts.Z.DeflateState.ds_bi_valid s) <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let ts1 := PngModel.Trees.tr_stored_block [] 0 last (RtDeflate14.d_ts t) in
  let x := ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.RefDeflStored2.sb_patch
    (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) len) in
  let t1 := RtDeflate14.flush_pending
              (RtDeflate14.setD_ts (PngModel.Trees.set_bw {| ZBitsOut.bw_out := RtDeflate14.patch_len4 len
                (ZBitsOut.bw_out (PngModel.Trees.ts_bw ts1));
                                        ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw ts1);
                                        ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw ts1) |} ts1) t) in
  (sti_g w m) x t1 pre_out pre_in
  /\ RtDeflate14.d_ls t1 = RtDeflate14.d_ls t
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm x) = ubsan_halts.Z.DeflateState.cs_input
    (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros w m s t pre_out pre_in last len Si Ha. cbv zeta.
  destruct Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (_ & _ & Epbl & _).
  pose proof (hb_range _ Hbv) as HB.
  (* the queue buffer is 2 ^ (m + 6) * 4, 512 .. 131072 bytes over the memory levels 1 .. 9 *)
  assert (Pb : 512 <= 2 ^ (m + 6) * 4 <= 131072).
  { destruct ((cfg_geom _ _) _ Hc) as (_ & Gm).
    assert (2 ^ 7 <= 2 ^ (m + 6)) by (apply Z.pow_le_mono_r; lia).
    assert (2 ^ (m + 6) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). lia. }
  destruct (tsb_hdr_b s last Hbv Hp) as (P1 & V1).
  pose proof (bw4_tr_stored_block s None 0 last ltac:(lia)) as F1.
  destruct (bw4_proj _ _ F1) as (_ & Est1 & _ & _).
  assert (L1 : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.tr_stored_block s None 0 last)) =
    2 ^ (m + 6) * 4)
    by (destruct F1 as (_ & L & _); lia).
  destruct (pair_tr_stored_block s t pre_out pre_in None 0 last [] Hrel Hsn Hpo ltac:(lia) ltac:(lia)
              (conj eq_refl eq_refl)) as (H1 & Hpo1 & Hsn1).
  clear F1.
  revert H1 Hpo1 Hsn1 P1 V1 Est1 L1.
  generalize (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) as x1.
  generalize (PngModel.Trees.tr_stored_block [] 0 last (RtDeflate14.d_ts t)) as ts1.
  intros ts1 x1 H1 Hpo1 Hsn1 P1 V1 Est1 L1.
  pose proof (dst_patch x1 t ts1 len pre_out pre_in H1 Hsn1 Hpo1 ltac:(lia)) as H2.
  destruct (patch_frame x1 len) as (Pp & Ppo & Pbv & Psn & Pst & Plen).
  revert H2 Pp Ppo Pbv Psn Pst Plen.
  generalize (ubsan_halts.Z.RefDeflStored2.sb_patch x1 len) as x2.
  generalize (PngModel.Trees.set_bw {| ZBitsOut.bw_out := RtDeflate14.patch_len4 len (ZBitsOut.bw_out
    (PngModel.Trees.ts_bw ts1));
                           ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw ts1);
                           ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw ts1) |} ts1) as ts2.
  intros ts2 x2 H2 Pp Ppo Pbv Psn Pst Plen.
  assert (Hst2 : ubsan_halts.Z.DeflateState.ds_strm x2 = ubsan_halts.Z.DeflateState.ds_strm s) by congruence.
  assert (Hok2 : fp_ok x2) by (unfold fp_ok; rewrite Hst2, Plen, L1; lia).
  assert (Hfr2 : flush_room x2) by (left; lia).
  assert (Hsn2 : ubsan_halts.Z.DeflateState.ds_sym_next x2 = 0) by congruence.
  pose proof (dst_flush_pending x2 _ pre_out pre_in H2 Hsn2 Hfr2 Hok2) as H3.
  destruct (s5_flush_all x2 ltac:(lia) ltac:(congruence) ltac:(lia) ltac:(rewrite Hst2; lia))
    as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  destruct (flush_pending_strm_in x2) as (I1 & I2 & I3 & _).
  destruct (rt_flush_pending_frame (RtDeflate14.setD_ts ts2 t)) as (G1 & _ & _ & G4 & G5 & G6 & G7 & G8 & _).
  cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ts] in G1, G4, G5, G6,
    G7, G8.
  revert H3 Q1 Q2 Q3 Q4 Q5 Q6 Q7 I1 I2 I3 G1 G4 G5 G6 G7 G8.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending x2) as x3. generalize (RtDeflate14.flush_pending
    (RtDeflate14.setD_ts ts2 t)) as t3.
  intros t3 x3 H3 Q1 Q2 Q3 Q4 Q5 Q6 Q7 I1 I2 I3 G1 G4 G5 G6 G7 G8.
  rewrite Hst2, Pp, P1 in Q5. rewrite Hst2, Pp, P1 in Q6. rewrite wrap64_id in Q6 by lia.
  rewrite Hst2 in I1, I2, I3.
  split; [|split; [exact G5|split; [lia|split; [exact I1|split; [exact I2|exact I3]]]]].
  constructor.
  - exact H3.
  - exact Q1.
  - exact Q2.
  - lia.
  - congruence.
  - lia.
  - lia.
  - rewrite Q5, Q6, Q7, Plen, L1. lia.
  - rewrite G1. exact Hc.
  - apply (rb_ok_frame t t3); [exact G4 | exact G6 | exact G8 | exact Hrb].
  - rewrite G5. exact Hwsz.
  - rewrite G5. exact Hbs.
  - rewrite G5. exact Hss.
  - rewrite G5, G7. exact Hdone.
  - rewrite G6. exact Hinl.   (* B4: per call, the input only *)
  - rewrite G5. exact Hwin.
  - rewrite G5. exact Hins.
Qed.
(* Corollary of the general lemma above. *)
Lemma sti_emit : forall s t pre_out pre_in last len,
  sti s t pre_out pre_in -> hb (ubsan_halts.Z.DeflateState.ds_bi_valid s) <= ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let ts1 := PngModel.Trees.tr_stored_block [] 0 last (RtDeflate14.d_ts t) in
  let x := ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.RefDeflStored2.sb_patch
    (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) len) in
  let t1 := RtDeflate14.flush_pending
              (RtDeflate14.setD_ts (PngModel.Trees.set_bw {| ZBitsOut.bw_out := RtDeflate14.patch_len4 len
                (ZBitsOut.bw_out (PngModel.Trees.ts_bw ts1));
                                        ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw ts1);
                                        ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw ts1) |} ts1) t) in
  sti x t1 pre_out pre_in
  /\ RtDeflate14.d_ls t1 = RtDeflate14.d_ls t
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm x) = ubsan_halts.Z.DeflateState.cs_input
    (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros s t pre_out pre_in last len Si Hh.
  pose proof (sti_emit_w 15 8 s t pre_out pre_in last len (sti_to_g _ _ _ _ Si) Hh) as W.
  cbv zeta in W |- *. destruct W as (S & R).
  split; [|exact R].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite RtParamsFacts.cf_flush_pending.
  exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

Lemma sti_lcopy_w : forall w m s t pre_out pre_in k,
  (sti_g w m) s t pre_out pre_in -> 0 <= k <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart
    (RtDeflate14.d_ls t) ->
  k <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let t' := RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k)
    (RtDeflate14.d_ls t))
              (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t)
                                          ++ RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                                            (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)) k)
                               (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t) - k)
                                  (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + k)
                                    (RtDeflate14.d_strm t)))) t) in
  (sti_g w m) (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) t' pre_out pre_in
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t') = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy
    s k)) = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - k
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros w m s t pre_out pre_in k Si Hk Hka. cbv zeta.
  destruct Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (_ & _ & Epbl & _).
  pose proof (dst_lcopy s t pre_out pre_in k Hrel ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H1.
  assert (Ex : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) = 0 /\
    ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) = 0
               /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) =
                 ubsan_halts.Z.DeflateState.ds_bi_valid s /\ ubsan_halts.Z.DeflateState.ds_sym_next
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) = 0
               /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) =
                 arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)
               /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) = ubsan_halts.Z.DeflateState.cs_avail_out
                 (ubsan_halts.Z.DeflateState.ds_strm s) - k
               /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) = ubsan_halts.Z.DeflateState.cs_total_out
                 (ubsan_halts.Z.DeflateState.ds_strm s) + k
               /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) = ubsan_halts.Z.DeflateState.cs_input
                 (ubsan_halts.Z.DeflateState.ds_strm s)
               /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) = ubsan_halts.Z.DeflateState.cs_next_in
                 (ubsan_halts.Z.DeflateState.ds_strm s)
               /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
                 (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)) = ubsan_halts.Z.DeflateState.cs_avail_in
                 (ubsan_halts.Z.DeflateState.ds_strm s)).
  { unfold ubsan_halts.Z.RefDeflStored4.st_lcopy. autorewrite with s5f_block_start s5f_strm s5c_total_out s5c_avail_out
    s5c_emit.
    unfold ubsan_halts.Z.DeflateState.cs_emit. autorewrite with s5c_out_rev. rewrite wrap64_id by lia.
    and_goal; first [assumption | reflexivity | lia]. }
  destruct Ex as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
  split; [|split; [reflexivity|split; [reflexivity|split; [exact X6|split; [exact X8|split; [exact X9|exact X10]]]]]].
  apply (mkSti_g w m); [exact H1 | rt_view; try first [assumption | lia
    | apply (rb_ok_frame t); [reflexivity | reflexivity | reflexivity | exact Hrb]] ..].
Qed.
(* Corollary of the general lemma above. *)
Lemma sti_lcopy : forall s t pre_out pre_in k,
  sti s t pre_out pre_in -> 0 <= k <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart
    (RtDeflate14.d_ls t) ->
  k <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let t' := RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k)
    (RtDeflate14.d_ls t))
              (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t)
                                          ++ RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                                            (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)) k)
                               (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t) - k)
                                  (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + k)
                                    (RtDeflate14.d_strm t)))) t) in
  sti (ubsan_halts.Z.RefDeflStored4.st_lcopy s k) t' pre_out pre_in
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t') = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy
    s k)) = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - k
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored4.st_lcopy s
    k)) = ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros s t pre_out pre_in k Si Hk Ho.
  pose proof (sti_lcopy_w 15 8 s t pre_out pre_in k (sti_to_g _ _ _ _ Si) Hk Ho) as W.
  cbv zeta in W |- *. destruct W as (S & R).
  split; [|exact R].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

Lemma sti_rdo_w : forall w m s t pre_out pre_in n,
  (sti_g w m) s t pre_out pre_in -> 0 < n <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    s) -> n <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let r := RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t) in
  let t' := RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (snd r) ++ fst r)
                           (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (snd r) - n)
                              (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (snd r) + n) (snd r)))) t in
  (sti_g w m) (ubsan_halts.Z.RefDeflStored6.st_rdo s n) t' pre_out pre_in
  /\ RtDeflate14.d_ls t' = RtDeflate14.d_ls t
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - n
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s n))
    = ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) + ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.RefDeflStored6.st_rdo s n))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) + n.
Proof.
  intros w m s t pre_out pre_in n Si Hn Hni. cbv zeta.
  destruct Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (_ & _ & Epbl & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  destruct (DMatchIface.dm_read_buf_next_out s t pre_out pre_in n Hrel Hrb ltac:(lia)) as (_ & A2 & A3 & _).
  pose proof (MReadBuf.m_s5_read_buf_next_out_eq s n) as E5. cbv zeta in E5.
  replace (Z.min n (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) with n in E5 by lia.
  specialize (E5 ltac:(lia)). rewrite E5 in A2. cbn [fst] in A2.
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai0 & _).
  destruct (MReadBuf.m_s5_rb_strm_fields (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s) n
              (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) n))
    as (R1 & R2 & R3 & _ & R5 & _ & R7 & _).
  assert (Er : ubsan_halts.Z.RefDeflStored6.st_rdo s n
               = (let x5 := ubsan_halts.Z.DeflateState.set_strm s (MReadBuf.s5_rb_strm
                 (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s) n
                                 (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                                   (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) n)) in
                  ubsan_halts.Z.DeflateState.set_strm x5 (ubsan_halts.Z.DeflateState.cset_total_out
                    (ubsan_halts.Z.DeflateState.cset_avail_out (ubsan_halts.Z.DeflateState.ds_strm x5)
                    (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm x5) - n))
                                   (wrap64 (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
                                     x5) + n))))).
  { unfold ubsan_halts.Z.RefDeflStored6.st_rdo. replace (negb (n =? 0)) with true by (symmetry; apply negb_true_iff,
    Z.eqb_neq; lia).
    rewrite E5. reflexivity. }
  rewrite Er. cbv zeta. clear Er E5.
  pose proof (dst_counters _ _ pre_out pre_in n A2) as H4.
  specialize (H4 ltac:(autorewrite with s5f_strm; rewrite R7; lia)).
  rewrite rt_counters_eq in H4.
  assert (Hrb' : rb_ok (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (snd (RtDeflate14.read_buf
    (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
                                                   ++ fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) n
                                                     (RtDeflate14.d_strm t)))
                          (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (snd (RtDeflate14.read_buf
                            (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t))) - n)
                             (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (snd (RtDeflate14.read_buf
                               (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t))) + n)
                                (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))))) t)).
  { apply (rb_ok_frame _ _ eq_refl eq_refl eq_refl A3). }
  pose proof (zlen_done_rel _ _ _ _ H4) as D1.
  pose proof ((rel_view_g w m) _ _ _ _ H4) as V4. rt_view_in V4. specialize (V4 Hc).
  destruct V4 as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  rt_view_in D1. rt_view_in Eai1.
  autorewrite with s5f_strm s5c_total_out s5c_avail_out in D1, Eai1 |- *.
  rewrite R2 in D1. rewrite R3 in Eai1.
  split; [|split; [reflexivity|split; [rewrite R5; lia|split; [exact R1|split; [rewrite R2, R3; lia|rewrite R2; reflexivity]]]]].
  apply (mkSti_g w m); [exact H4 | autorewrite with s5f_strm s5c_total_out s5c_avail_out; rewrite ?R5, ?R7;
                           rewrite ?wrap64_id by lia; rt_view; try first [assumption | lia | exact Hrb'] ..].
Qed.
(* Corollary of the general lemma above. *)
Lemma sti_rdo : forall s t pre_out pre_in n,
  sti s t pre_out pre_in -> 0 < n <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) -> n
    <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let r := RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t) in
  let t' := RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (snd r) ++ fst r)
                           (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (snd r) - n)
                              (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (snd r) + n) (snd r)))) t in
  sti (ubsan_halts.Z.RefDeflStored6.st_rdo s n) t' pre_out pre_in
  /\ RtDeflate14.d_ls t' = RtDeflate14.d_ls t
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - n
  /\ ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s n))
    = ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) + ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.RefDeflStored6.st_rdo s n))
     = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) +
       ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored6.st_rdo s
    n)) = ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) + n.
Proof.
  intros s t pre_out pre_in n Si Hn Hi.
  pose proof (sti_rdo_w 15 8 s t pre_out pre_in n (sti_to_g _ _ _ _ Si) Hn Hi) as W.
  cbv zeta in W |- *. destruct W as (S & R).
  split; [|exact R].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  One trip                                                              *)
(* ------------------------------------------------------------------------- *)

Ltac trip_brk Si :=
  cbn [fst snd]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Si|];
  split; [intros _; reflexivity|]; split; [intros Hf; discriminate Hf|];
  repeat split; try (symmetry; assumption); try lia.

Theorem st_trip_w : forall w m s t pre_out pre_in mb,
  (sti_g w m) s t pre_out pre_in ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_body s Z_FINISH mb in
  let rR := RtDeflate14.dst_step Z_FINISH mb t in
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
  intros w m s t pre_out pre_in mb Si. cbv zeta.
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
  (* B4: the window bytes left are at most 2 * 2^w <= 2^16, and this call's input + 2^16 < 2^32 *)
  assert (Pw : 2 ^ w <= 2 ^ 15) by (apply Z.pow_le_mono_r; [lia | destruct (cfg_geom _ _ _ Hc); lia]).
  assert (P15 : 2 ^ 15 = 32768) by reflexivity. assert (P16 : 2 ^ 16 = 65536) by reflexivity.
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
  rewrite ?fin_eq_rt, ?fin_nf_rt, ?fin_eq_s5, ?fin_nf_s5.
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
  remember (if true && (LEN =? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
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
(* Corollary of the general lemma above. *)
Theorem st_trip : forall s t pre_out pre_in mb,
  sti s t pre_out pre_in ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_body s Z_FINISH mb in
  let rR := RtDeflate14.dst_step Z_FINISH mb t in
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
  intros s t pre_out pre_in mb Si.
  pose proof (st_trip_w 15 8 s t pre_out pre_in mb (sti_to_g _ _ _ _ Si)) as W.
  cbv zeta in W |- *. destruct W as (E1 & E2 & S & R).
  split; [exact E1|]. split; [exact E2|]. split; [|exact R].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite RtParamsFacts.cf_dst_step.
  exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The loop: the two fuels both suffice                                  *)
(* ------------------------------------------------------------------------- *)

(** A trip that does not break spends five output bytes, so [avail_out / 5 + 1]
    trips reach a break or the last block; S5 runs [avail_out + 1], RT
    [avail_out / 5 + 3]. *)
(** A trip that does not break spends five output bytes, so [avail_out / 5 + 1]
    trips reach a break or the last block; S5 runs [avail_out + 1], RT
    [avail_out / 5 + 3]. *)
Theorem st_loop_w : forall w m f5 fR s t pre_out pre_in mb,
  (sti_g w m) s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat f5 ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat fR ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_loop f5 s Z_FINISH mb in
  let rR := RtDeflate14.dst_loop fR Z_FINISH mb t in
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
  induction f5 as [|f IH]; intros fR s t pre_out pre_in mb Si H5 HR; cbv zeta.
  - pose proof ((si_aout_g w m) _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
  - destruct fR as [|g].
    + pose proof ((si_aout_g w m) _ _ _ _ Si). pose proof (Z.div_pos (ubsan_halts.Z.DeflateState.cs_avail_out
      (ubsan_halts.Z.DeflateState.ds_strm s)) 5). lia.
    + rewrite ubsan_halts.Z.RefDeflStored6.sloop_S. cbn [RtDeflate14.dst_loop].
      pose proof ((st_trip_w w m) s t pre_out pre_in mb Si) as T. cbv zeta in T.
      destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_body s Z_FINISH mb) as [[s1 last] broke].
      destruct (RtDeflate14.dst_step Z_FINISH mb t) as [[brokeR lastR] t1].
      cbn [fst snd] in T. destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9). subst brokeR lastR.
      destruct broke.
      * cbn [fst snd]. rewrite (T4 eq_refl).
        split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
        split; [exact T8|exact T9].
      * specialize (T5 eq_refl). pose proof ((si_aout_g w m) _ _ _ _ T3) as Ha1.
        destruct (Z.eqb_spec last 0) as [L0|L0]; cbn [fst snd].
        -- destruct (IH g s1 t1 pre_out pre_in mb T3 ltac:(lia) ltac:(lia)) as (U1 & U2 & U3 & U4 & U5 & U6).
           split; [exact U1|]. split; [exact U2|]. split; [congruence|]. split; [lia|].
           split; [congruence|lia].
        -- split; [reflexivity|]. split; [exact T3|]. split; [exact T6|]. split; [exact T7|].
           split; [exact T8|exact T9].
Qed.
(* Corollary of the general lemma above. *)
Theorem st_loop : forall f5 fR s t pre_out pre_in mb,
  sti s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat f5 ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) / 5 + 1 <= Z.of_nat fR ->
  let r5 := ubsan_halts.Z.DeflateBlk.deflate_stored_loop f5 s Z_FINISH mb in
  let rR := RtDeflate14.dst_loop fR Z_FINISH mb t in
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
  intros f5 fR s t pre_out pre_in mb Si H5 HR.
  pose proof (st_loop_w 15 8 f5 fR s t pre_out pre_in mb (sti_to_g _ _ _ _ Si) H5 HR) as W.
  cbv zeta in W |- *. destruct W as (E1 & S & R).
  split; [exact E1|]. split; [|exact R].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite RtParamsFacts.cf_dst_loop.
  exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.
