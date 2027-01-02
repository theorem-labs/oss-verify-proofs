(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallC — J2-M4 (c): the emitter invariant after a flush that may leave bytes queued
      (            ,           ; WIP)

    [BrFlushBlock.em_after_flush] gives [em_inv] only when the flush leaves output room: its one use of the room is
    [BrDFlush.flush_pending_drained] (queue empty, pending_out 0).  Without the room the queue may keep bytes, and
    the state is in [IRelCall.em_core_b].  First piece: [flush_pending_queue], the queue's bounds after any
    flush_pending. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface
  Core.Bridge.DEmit.DEmitDefsG Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.TreeModel
  ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeE5 ubsan_halts.Z.OverlayCoreL ubsan_halts.Z.RefDeflSafeFBT
  ubsan_halts.Z.RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTrFlush Core.Bridge.DEmit.BrFbKit Core.Bridge.DEmit.BrFlushBlock.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.BrFbFin
  Core.Bridge.DEmit.BrTrFlushDefs Core.Bridge.DEmit.BrZKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** A state with an empty queue is in [em_core_b]. *)
Lemma em_core_b_to_w : forall s, em_core_b s -> em_core_b_w s.
Proof. intros s H. constructor; [exact (em_inv_w_of _ (eb_core _ H))|exact (eb_q _ H)]. Qed.
Lemma em_core_b_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b_w s -> em_core_b s.
Proof.
  intros s L H. constructor; [|exact (ebw_q _ H)].
  exact (em_inv_of_w (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0) L
    (ebw_core _ H)).
Qed.
(** A state with an empty queue is in [em_core_b_w]. *)
Lemma em_core_b_of_g : forall s, em_inv_w s -> em_core_b_w s.
Proof.
  intros s [H Hn]. pose proof H as H'. destruct H'.
  constructor.
  - split; [|exact Hn].
    destruct H. constructor.
    all: first [ assumption | reflexivity | match goal with Hx : _ |- _ => exact Hx end ].
  - (* the destruct named the fields' facts after the fields *)
    split; [lia|]. split; [lia|]. split; [rewrite ecw_pending, ecw_pout; lia|]. intros _. exact ecw_pout.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply mt_inv_to_g; eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption) ].

Lemma em_core_b_of : forall s, em_inv s -> em_core_b s.
Proof.
  intros s H. apply em_core_b_of_w; [exact (proj1 (ec_lbs s (proj1 H)))|].
  exact (em_core_b_of_g s (em_inv_w_of s H)).
Qed.

(** After any flush_pending from an unshifted queue: the queue stays inside the buffer and bi_valid <= 7. *)
Lemma flush_pending_queue : forall s,
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 -> 0 <= ubsan_halts.Z.DeflateState.ds_pending s ->
    ubsan_halts.Z.DeflateState.ds_pending s + 2 <= arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  ubsan_halts.Z.DeflateState.ds_pending s + 2 < 2 ^ 32 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 -> 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.flush_pending s) /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s)
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.flush_pending s) +
    ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s) <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateLz.flush_pending s) <= 7
  /\ (ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s) = 0 ->
    ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.flush_pending s) = 0).
Proof.
  intros s Hpo Hp Hpl Hp32 Hbv Ha. destruct (bi_flush_facts s Hbv) as (P1 & P2 & P3 & P4).
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits. cbv zeta.
  revert P1 P2 P3 P4. generalize (ubsan_halts.Z.Trees.bi_flush s) as s1. intros s1 P1 P2 P3 P4.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_pending s1)) by lia. rewrite P3.
  destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s))
    (ubsan_halts.Z.DeflateState.ds_pending s1)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) 0) as [E0|E0].
    + rewrite P2, Hpo. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P4| intros _; reflexivity].
    + split_ifs; autorewrite with s5f_pending s5f_strm s5f_pending_out s5c_emit s5c_avail_out s5c_total_out;
        rewrite ?P2, ?Hpo; (split; [lia|]); (split; [lia|]); (split; [lia|]); (split; [exact P4|]); intros; lia.
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_pending s1) 0) as [E0|E0].
    + rewrite P2, Hpo. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P4| intros _; reflexivity].
    + autorewrite with s5f_pending s5f_strm s5f_pending_out s5c_emit s5c_avail_out s5c_total_out.
      replace (ubsan_halts.Z.DeflateState.ds_pending s1 - ubsan_halts.Z.DeflateState.ds_pending s1) with 0 by lia. cbn
        [Z.eqb].
      autorewrite with s5f_pending_out s5f_pending s5f_strm.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P4| intros _; reflexivity].
Qed.

(** [BrFlushBlock.em_after_flush] without the output room: [em_core_b] after flush_block_only's flush. *)
Lemma em_after_flush_b : forall s s8 t9 v,
  em_core s ->
  ubsan_halts.Z.RefDeflSafeFB.fb_post s 0 s8 \/ ubsan_halts.Z.RefDeflSafeFB.fb_post s 1 s8 ->
  ubsan_halts.Z.DeflateState.ds_level s8 = ubsan_halts.Z.DeflateState.ds_level s ->
    ubsan_halts.Z.DeflateState.ds_strategy s8 = ubsan_halts.Z.DeflateState.ds_strategy s ->
  ubsan_halts.Z.DeflateState.ds_lit_bufsize s8 = ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
    ubsan_halts.Z.DeflateState.ds_sym_end s8 = ubsan_halts.Z.DeflateState.ds_sym_end s ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.flush_pending
    (ubsan_halts.Z.DeflateState.set_block_start s8 v))) = RtDeflate14.zs_availout (RtDeflate14.d_strm
    (RtDeflate14.flush_pending t9)) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.flush_pending
    (ubsan_halts.Z.DeflateState.set_block_start s8 v))) = RtDeflate14.zs_totalout (RtDeflate14.d_strm
    (RtDeflate14.flush_pending t9)) ->
  RtDeflate14.zs_availout (RtDeflate14.d_strm t9) = ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t9) = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  em_core_b (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateState.set_block_start s8 v)).
Proof.
  intros s s8 t9 v H FP E1 E2 E3 E4 HA HT RA RT0.
  assert (FP' : exists last, ubsan_halts.Z.RefDeflSafeFB.fb_post s last s8) by (destruct FP as [FP|FP]; eexists; exact
    FP).
  destruct FP' as [last FP0].
  destruct FP0 as [_ _ Fstrm Fsn _ Fopt Fstat Flt Fdt Fbt Ftl Ffc Fdl Fdep Fblc Fpend Fpout Fbiv _ Fbib Fpbl Fpbb].
  em_names H.
  set (x := ubsan_halts.Z.DeflateState.set_block_start s8 v) in *.
  set (y := ubsan_halts.Z.DeflateLz.flush_pending x) in *.
  destruct (fp_bs_frame s8 v) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  fold x y in G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16.
  destruct Fstrm as (dt & Hst & Hdt).
  assert (Hx_strm : ubsan_halts.Z.DeflateState.ds_strm x = ubsan_halts.Z.DeflateState.cset_data_type
    (ubsan_halts.Z.DeflateState.ds_strm s) dt) by (subst x; autorewrite with s5f_block_start; exact Hst).
  assert (Hx_pb : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf x) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s *
    4) by (subst x; autorewrite with s5f_block_start; exact Fpbl).
  assert (Hx_av : ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) by (rewrite Hx_strm; reflexivity).
  destruct (flush_pending_queue x) as (Q1 & Q2 & Q3 & Q4 & Q5).
  { subst x; autorewrite with s5f_block_start. exact Fpout. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { rewrite Hx_pb. subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. exact Fbiv. }
  { rewrite Hx_av. lia. }
  fold y in Q1, Q2, Q3, Q4.
  destruct (rt_flush_pending_out t9) as (O1 & O2 & O3); [lia|].
  assert (Hy_dt : ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm y) = dt).
  { subst y. destruct (flush_pending_strm_in x) as (_ & _ & _ & _ & _ & S6). rewrite S6, Hx_strm. reflexivity. }
  assert (Hy_pb : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf y) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s *
    4) by (subst y; rewrite flush_pending_pb_len; exact Hx_pb).
  destruct (ubsan_halts.Z.RefDeflSafeFBT.BQ_fresh y) as ((BQ1 & BQ2 & BQ3 & BQ4) & BN).
  { rewrite G5. exact Fsn. }
  { intros c Hc. rewrite G8. exact (Flt c Hc). }
  { intros d Hd. rewrite G10. exact (Fdt d Hd). }
  { intros b Hb. rewrite G12. exact (Fbt b Hb). }
  constructor.
  - split.
    2: { change (ubsan_halts.Z.DeflateOverlay.nsym y < ubsan_halts.Z.DeflateState.ds_lit_bufsize y - 1). rewrite BN, G3,
      E3. lia. }
    constructor.
    all: autorewrite with s5f_pending s5f_pending_out.
    + rewrite G1, E1. exact Elev.
    + rewrite G2, E2. exact Estr.
    + rewrite Hy_dt. exact Hdt.
    + rewrite G3, E3. exact Elbs.
    + rewrite G3, E3. exact Elbs2.
    + rewrite Hy_pb, G3, E3. reflexivity.
    + rewrite G4, G3, E4, E3. exact Esymend.
    + reflexivity.
    + reflexivity.
    + exact Q4.
    + subst y. apply flush_pending_bib. subst x. autorewrite with s5f_block_start. exact Fbib.
    + subst y. apply flush_pending_pbb. subst x. autorewrite with s5f_block_start. exact Fpbb.
    + rewrite HT. lia.
    + rewrite HA. lia.
    + rewrite HA, HT, Hy_pb. lia.
    + exact BQ1.
    + change (0 <= ubsan_halts.Z.DeflateOverlay.nsym y <= ubsan_halts.Z.DeflateState.ds_lit_bufsize y - 1). rewrite G3,
      E3. pose proof BQ2. lia.
    + exact BQ3.
    + exact BQ4.
    + rewrite G6. exact Fopt.
    + rewrite G7. exact Fstat.
    + unfold ubsan_halts.Z.TreeModel.tree_lens in *. autorewrite with s5f_pending s5f_pending_out.
      rewrite G8, G9, G10, G11, G12, G13, G14, G15, G16. exact Ftl.
    + intros [| |] i; cbn [ubsan_halts.Z.DeflateState.tree_fc]; autorewrite with s5f_pending s5f_pending_out;
        [rewrite G8 | rewrite G10 | rewrite G12]; [apply (Ffc ubsan_halts.Z.DeflateState.TL) | apply (Ffc
          ubsan_halts.Z.DeflateState.TD) | apply (Ffc ubsan_halts.Z.DeflateState.TB)].
    + intros [| |] i; cbn [ubsan_halts.Z.DeflateState.tree_dl]; autorewrite with s5f_pending s5f_pending_out;
        [rewrite G9 | rewrite G11 | rewrite G13]; [apply (Fdl ubsan_halts.Z.DeflateState.TL) | apply (Fdl
          ubsan_halts.Z.DeflateState.TD) | apply (Fdl ubsan_halts.Z.DeflateState.TB)].
    + rewrite G16. exact Fdep.
    + rewrite G14. exact Fblc.
  - rewrite Hy_pb, <- Hx_pb. split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3| exact Q5].
Qed.

(** [BrFlushBlock.br_flush_block_only]'s invariant half without the room: [em_core_b]. *)
Theorem br_flush_block_only_b : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  em_core_b (ubsan_halts.Z.DeflateLz.flush_block_only s last).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast) as FE.
  destruct (RefDeflSafeE5.FB_CALL_intro OverlayCoreL.overlay_core_proof s last FE) as [_ FP].
  pose proof (br_tr_flush_block s t pre_out pre_in last Hrel Hem Hlz Hlast) as R8.
  rewrite s5_fbo_eq.
  set (s8 := ubsan_halts.Z.Trees.tr_flush_block s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
    (ubsan_halts.Z.DeflateOverlay.fb_len s) last) in *.
  set (t8 := rt_fb_state t last) in *.
  assert (Hss : ubsan_halts.Z.DeflateState.ds_strstart s8 = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)).
  { destruct R8 as (_ & L8 & _). unfold lz_rel in L8. cbv zeta in L8.
    destruct L8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lss & _). exact Lss. }
  rewrite Hss.
  pose proof (dst_block_start s8 t8 pre_out pre_in (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) R8) as R9.
  change (RtDeflate14.d_ls t8) with (RtDeflate14.d_ls t) in R9.
  set (t9 := RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))
    (RtDeflate14.d_ls t)) t8) in *.
  set (s9 := ubsan_halts.Z.DeflateState.set_block_start s8 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))) in *.
  pose proof FP as FP'.
  destruct FP' as [_ _ Fstrm Fsn _ _ _ _ _ _ _ _ _ _ _ Fpend Fpout Fbiv _ _ Fpbl _].
  destruct Fstrm as (dt & Hst & _).
  pose proof Hem as Hem'. em_names Hem'.
  assert (Hsn9 : ubsan_halts.Z.DeflateState.ds_sym_next s9 = 0) by (subst s9; autorewrite with s5f_block_start; exact
    Fsn).
  assert (Hfr9 : flush_room s9).
  { right. subst s9. unfold room. autorewrite with s5f_block_start. split; [exact Fpout|]. lia. }
  assert (Hok9 : fp_ok s9).
  { unfold fp_ok. subst s9. autorewrite with s5f_block_start. rewrite Hst, Fpbl.
    cbn [ubsan_halts.Z.DeflateState.cs_avail_out ubsan_halts.Z.DeflateState.cs_total_out
      ubsan_halts.Z.DeflateState.cset_data_type]. lia. }
  pose proof (dst_flush_pending s9 t9 pre_out pre_in R9 Hsn9 Hfr9 Hok9) as R10.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  pose proof R8 as (Hg8 & _).
  unfold geom_rel in Hg, Hg8. cbv zeta in Hg, Hg8.
  destruct Hg as (Glev & Gstr & _ & _ & _ & _ & _ & _ & _ & Glbs & _ & Gse & _).
  destruct Hg8 as (Glev8 & Gstr8 & _ & _ & _ & _ & _ & _ & _ & Glbs8 & _ & Gse8 & _).
  unfold strm_rel in Hm. cbv zeta in Hm. destruct Hm as (_ & _ & _ & _ & _ & _ & _ & Mav & _ & Mtot & _).
  pose proof R10 as (_ & _ & _ & _ & _ & M10). unfold strm_rel in M10. cbv zeta in M10.
  destruct M10 as (_ & _ & _ & _ & _ & _ & _ & Mav10 & _ & Mtot10 & _).
  apply (em_after_flush_b s s8 t9 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) Hem).
  - destruct (Z.eq_dec last 0) as [->|N]; [left; exact FP | right; replace last with 1 in FP by lia; exact FP].
  - change (Chunk.dg_level (RtDeflate14.d_cfg t8)) with (Chunk.dg_level (RtDeflate14.d_cfg t)) in Glev8. congruence.
  - change (Chunk.dg_strategy (RtDeflate14.d_cfg t8)) with (Chunk.dg_strategy (RtDeflate14.d_cfg t)) in Gstr8.
    congruence.
  - change (Chunk.dg_lit_bufsize (RtDeflate14.d_cfg t8)) with (Chunk.dg_lit_bufsize (RtDeflate14.d_cfg t)) in Glbs8.
    congruence.
  - change (Chunk.dg_sym_end (RtDeflate14.d_cfg t8)) with (Chunk.dg_sym_end (RtDeflate14.d_cfg t)) in Gse8. congruence.
  - symmetry. exact Mav10.
  - symmetry. exact Mtot10.
  - exact Mav.
  - exact Mtot.
Qed.

(** The flush_block pair's state is in [em_core_b], whatever room the flush leaves. *)
Theorem pair_flush_block_b : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  em_core_b (fst (ubsan_halts.Z.DeflateBlk.flush_block s last)).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (br_flush_block_only_b s t pre_out pre_in last Hrel Hem Hlz Hlast) as B.
  unfold ubsan_halts.Z.DeflateBlk.flush_block. cbv zeta.
  (* [fb14] zlib 1.4's FLUSH_BLOCK: every arm returns flush_block_only's state *)
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; exact B.
Qed.
Theorem em_pairs_w_2048 : em_pairs_w 2048.
Proof.
  constructor.
  - intros s t po pi c Hd He L.
    destruct (pair_tr_tally_lit s t po pi c Hd (em_inv_of_w s L He)) as (A1 & A2 & A3 & A4).
    split; [exact A1|]. split; [exact A2|]. split; [exact (em_core_w_of _ A3)|].
    intros E. exact (em_inv_w_of _ (A4 E)).
  - intros s t po pi d n Hd He L Hdn.
    destruct (pair_tr_tally_dist s t po pi d n Hd (em_inv_of_w s L He) Hdn) as (A1 & A2 & A3 & A4).
    split; [exact A1|]. split; [exact A2|]. split; [exact (em_core_w_of _ A3)|].
    intros E. exact (em_inv_w_of _ (A4 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    destruct (pair_flush_block_only s t po pi z Hd (em_core_of_w s L He) Hfb Hz) as (A1 & A2).
    split; [exact A1|]. intros E. exact (em_inv_w_of _ (A2 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    destruct (pair_flush_block s t po pi z Hd (em_core_of_w s L He) Hfb Hz) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. intros E. exact (em_inv_w_of _ (A3 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    exact (em_core_b_to_w _ (br_flush_block_only_b s t po pi z Hd (em_core_of_w s L He) Hfb Hz)).
  - intros s t po pi z Hd He L Hfb Hz.
    exact (em_core_b_to_w _ (pair_flush_block_b s t po pi z Hd (em_core_of_w s L He) Hfb Hz)).
Qed.
(** At memory level m >= 5 the walks' hypothesis holds today. *)
Corollary em_pairs_w_hi : forall m, 5 <= m -> em_pairs_w (2 ^ (m + 6)).
Proof.
  intros m Hm. apply (em_pairs_w_mono 2048); [|exact em_pairs_w_2048].
  change 2048 with (2 ^ 11). apply Z.pow_le_mono_r; lia.
Qed.
