(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLazy3 — group M: pair D15, the three exits of a
    [deflate_slow] trip, cut out of both models.

    After the search a trip either emits the previous match and inserts the
    strings it covers (branch A: [s5_slow_A] / [rt_slow_A], then the flush
    of a full symbol buffer, [s5_flush_step] / [rt_flush_step]), or emits
    the pending literal (branch B: [s5_slow_B] / [rt_slow_B], flushing in
    the middle and returning [need_more] on a full output buffer), or only
    makes the current string the pending one (branch C).  The shape lemmas
    cut each model's trip there.  [trip_facts] collects the RT facts the
    end of a trip needs for [mt_inv] ([mt_inv_of_tf]) and for the flush
    ([fb_lz_of_tf]); [rt_slow_A_facts], [rt_slow_B_facts] and
    [rt_slow_C_facts] give them per branch. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2.
Import ListNotations.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  S5's trip                                                             *)
(* ------------------------------------------------------------------------- *)

(** [deflate_slow_body] after the search, verbatim. *)
Definition s5_slow_emit0 (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state *
  ubsan_halts.Z.DeflateBlk.loop_out :=
  if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_prev_length s) && Z.leb
    (ubsan_halts.Z.DeflateState.ds_match_length s) (ubsan_halts.Z.DeflateState.ds_prev_length s) then
    let max_insert := wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s + ubsan_halts.Z.DeflateState.ds_lookahead s -
      ubsan_halts.Z.DeflateState.MIN_MATCH) in
    let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_dist s (wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s - 1 -
      ubsan_halts.Z.DeflateState.ds_prev_match s))
                                          (ubsan_halts.Z.DeflateState.ds_prev_length s -
                                            ubsan_halts.Z.DeflateState.MIN_MATCH) in
    let s := ubsan_halts.Z.DeflateState.set_lookahead s (wrap32 (ubsan_halts.Z.DeflateState.ds_lookahead s -
      (ubsan_halts.Z.DeflateState.ds_prev_length s - 1))) in
    let s := ubsan_halts.Z.DeflateState.set_prev_length s (ubsan_halts.Z.DeflateState.ds_prev_length s - 2) in
    let s := ubsan_halts.Z.DeflateBlk.deflate_slow_insert (Z.to_nat (ubsan_halts.Z.DeflateState.ds_prev_length s)) s
      max_insert in
    let s := ubsan_halts.Z.DeflateState.set_match_available s 0 in
    let s := ubsan_halts.Z.DeflateState.set_match_length s (ubsan_halts.Z.DeflateState.MIN_MATCH - 1) in
    let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    if bflush then
      let '(s, r) := ubsan_halts.Z.DeflateBlk.flush_block s 0 in
      match r with Some bs => (s, ubsan_halts.Z.DeflateBlk.LRet bs) | None => (s, ubsan_halts.Z.DeflateBlk.LCont) end
    else (s, ubsan_halts.Z.DeflateBlk.LCont)
  else if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_match_available s) 0) then
    let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
      (ubsan_halts.Z.DeflateState.ds_strstart s - 1)) in
    let s := if bflush then
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.flush_block_only s 0 else s in
    let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    let s := ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1) in
    if Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) 0 then (s,
      ubsan_halts.Z.DeflateBlk.LRet
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.need_more) else (s,
      ubsan_halts.Z.DeflateBlk.LCont)
  else
    let s := ubsan_halts.Z.DeflateState.set_match_available s 1 in
    let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    let s := ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1) in
    (s, ubsan_halts.Z.DeflateBlk.LCont).

Definition s5_slow_A (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state * bool :=
  let max_insert := wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s + ubsan_halts.Z.DeflateState.ds_lookahead s -
    ubsan_halts.Z.DeflateState.MIN_MATCH) in
  let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_dist s (wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s - 1 -
    ubsan_halts.Z.DeflateState.ds_prev_match s))
                                        (ubsan_halts.Z.DeflateState.ds_prev_length s -
                                          ubsan_halts.Z.DeflateState.MIN_MATCH) in
  let s := ubsan_halts.Z.DeflateState.set_lookahead s (wrap32 (ubsan_halts.Z.DeflateState.ds_lookahead s -
    (ubsan_halts.Z.DeflateState.ds_prev_length s - 1))) in
  let s := ubsan_halts.Z.DeflateState.set_prev_length s (ubsan_halts.Z.DeflateState.ds_prev_length s - 2) in
  let s := ubsan_halts.Z.DeflateBlk.deflate_slow_insert (Z.to_nat (ubsan_halts.Z.DeflateState.ds_prev_length s)) s
    max_insert in
  let s := ubsan_halts.Z.DeflateState.set_match_available s 0 in
  let s := ubsan_halts.Z.DeflateState.set_match_length s (ubsan_halts.Z.DeflateState.MIN_MATCH - 1) in
  let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
  (s, bflush).

Definition s5_slow_B_state (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
    (ubsan_halts.Z.DeflateState.ds_strstart s - 1)) in
  let s := if bflush then
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.flush_block_only s 0 else s in
  let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
  ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1).

Definition s5_slow_B (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state *
  ubsan_halts.Z.DeflateBlk.loop_out :=
  let s := s5_slow_B_state s in
  if Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) 0 then (s,
    ubsan_halts.Z.DeflateBlk.LRet
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.need_more) else (s,
    ubsan_halts.Z.DeflateBlk.LCont).

Definition s5_slow_C (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  let s := ubsan_halts.Z.DeflateState.set_match_available s 1 in
  let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
  ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1).

Definition s5_slow_emit (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state *
  ubsan_halts.Z.DeflateBlk.loop_out :=
  if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_prev_length s) && Z.leb
    (ubsan_halts.Z.DeflateState.ds_match_length s) (ubsan_halts.Z.DeflateState.ds_prev_length s)
  then s5_flush_step (fst (s5_slow_A s)) (snd (s5_slow_A s))
  else if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_match_available s) 0) then s5_slow_B s
  else (s5_slow_C s, ubsan_halts.Z.DeflateBlk.LCont).

Lemma m_s5_emit_split : forall s, s5_slow_emit0 s = s5_slow_emit s.
Proof.
  intros s. unfold s5_slow_emit0, s5_slow_emit, s5_slow_A, s5_slow_B, s5_slow_B_state, s5_slow_C. cbv zeta.
  destruct (Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_prev_length s) && Z.leb
    (ubsan_halts.Z.DeflateState.ds_match_length s) (ubsan_halts.Z.DeflateState.ds_prev_length s)).
  - destruct (ubsan_halts.Z.Trees.tr_tally_dist s (wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s - 1 -
    ubsan_halts.Z.DeflateState.ds_prev_match s))
                (ubsan_halts.Z.DeflateState.ds_prev_length s - ubsan_halts.Z.DeflateState.MIN_MATCH)). reflexivity.
  - destruct (negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_match_available s) 0)); [|reflexivity].
    destruct (ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
      (ubsan_halts.Z.DeflateState.ds_strstart s - 1))). reflexivity.
Qed.

Lemma m_s5_slow_body_shape : forall s flush,
  ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush
  = match s5_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => s5_slow_emit (s5_slow_l2 s')
    end.
Proof.
  intros s flush. unfold ubsan_halts.Z.DeflateBlk.deflate_slow_body. fold (s5_early s flush).
  destruct (s5_early s flush) as [s' [o|]]; [reflexivity|].
  rewrite <- m_s5_emit_split. unfold s5_slow_l2.
  destruct (if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_lookahead s') then
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s'
    (ubsan_halts.Z.DeflateState.ds_strstart s')
            else (s', ubsan_halts.Z.DeflateState.NIL)) as [s0 hh].
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's trip                                                             *)
(* ------------------------------------------------------------------------- *)

Definition rt_slow_A (s2 : RtDeflate14.DSt) : bool * RtDeflate14.DSt :=
  let g := RtDeflate14.d_cfg s2 in
  let l2 := RtDeflate14.d_ls s2 in
  let max_insert := RtDeflate14.ls_strstart l2 + RtDeflate14.ls_lookahead l2 - Chunk.MIN_MATCH in
  let tt := PngModel.Trees.tr_tally_dist (RtDeflate14.ls_strstart l2 - 1 - RtDeflate14.ls_prevmatch l2)
                             (RtDeflate14.ls_prevlen l2 - Chunk.MIN_MATCH) (Chunk.dg_sym_end g) (RtDeflate14.d_ts s2) in
  let l3 := RtDeflate14.setL_prevlen (RtDeflate14.ls_prevlen l2 - 2)
              (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l2 - (RtDeflate14.ls_prevlen l2 - 1)) l2) in
  let l4 := RtDeflate14.ds_insert (Z.to_nat (RtDeflate14.ls_prevlen l3) + 1) g max_insert l3 in
  let l5 := RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l4 + 1)
              (RtDeflate14.setL_matchlen (Chunk.MIN_MATCH - 1) (RtDeflate14.setL_matchavail 0 l4)) in
  (fst tt, RtDeflate14.setD_ls l5 (RtDeflate14.setD_ts (snd tt) s2)).

Definition rt_slow_B_state (s2 : RtDeflate14.DSt) : RtDeflate14.DSt :=
  let g := RtDeflate14.d_cfg s2 in
  let l2 := RtDeflate14.d_ls s2 in
  let tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1)) (Chunk.dg_sym_end g)
    (RtDeflate14.d_ts s2) in
  let s3 := RtDeflate14.setD_ts (snd tt) s2 in
  let s4 := if fst tt then RtDeflate14.flush_block_only 0 s3 else s3 in
  RtDeflate14.setD_ls (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead (RtDeflate14.d_ls s4) - 1)
               (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls s4) + 1) (RtDeflate14.d_ls s4)))
                 s4.

Definition rt_slow_B (s2 : RtDeflate14.DSt) : RtDeflate14.DsStep :=
  let s5 := rt_slow_B_state s2 in
  if Z.eqb (RtDeflate14.zs_availout (RtDeflate14.d_strm s5)) 0 then RtDeflate14.DsRet RtDeflate14.NeedMore s5 else
    RtDeflate14.DsCont s5.

Definition rt_slow_C (s2 : RtDeflate14.DSt) : RtDeflate14.DSt :=
  let l2 := RtDeflate14.d_ls s2 in
  RtDeflate14.setD_ls (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l2 - 1)
               (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l2 + 1) (RtDeflate14.setL_matchavail 1 l2))) s2.

Definition rt_slow_emit (s2 : RtDeflate14.DSt) : RtDeflate14.DsStep :=
  let l2 := RtDeflate14.d_ls s2 in
  if (Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_prevlen l2)) && (Z.leb (RtDeflate14.ls_matchlen l2) (RtDeflate14.ls_prevlen
    l2))
  then rt_flush_step (fst (rt_slow_A s2)) (snd (rt_slow_A s2))
  else if negb (Z.eqb (RtDeflate14.ls_matchavail l2) 0) then rt_slow_B s2
  else RtDeflate14.DsCont (rt_slow_C s2).

Lemma m_rt_ds_body_shape : forall flush p0,
  RtDeflate14.ds_body flush p0 = rt_slow_emit (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0).
Proof.
  intros flush p0. unfold rt_slow_emit, rt_flush_step.
  (* [fb14] RT's loop body calls RT's FLUSH_BLOCK at 0; the twin's at 0 is the same term once reduced *)
  assert (F : forall s,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 s
    = RtDeflate14.flush_block 0 s) by reflexivity.
  rewrite <- !F. clear F.
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  RT's end of trip, per branch                                          *)
(* ------------------------------------------------------------------------- *)

Record trip_facts (p0 t3 : RtDeflate14.DSt) : Prop := mkTripFacts {
  tf_frame : rt_frame p0 t3;
  tf_win : RtDeflate14.ls_window (RtDeflate14.d_ls t3) = RtDeflate14.ls_window (RtDeflate14.d_ls p0);
  tf_hw : RtDeflate14.ls_highwater (RtDeflate14.d_ls t3) = RtDeflate14.ls_highwater (RtDeflate14.d_ls p0);
  tf_ma : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3) = 0
          \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3) = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
            t3));
  tf_ml : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t3) <= 258;
  tf_pl : 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t3) <= 258;
  tf_sum : RtDeflate14.ls_strstart (RtDeflate14.d_ls t3) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t3)
           = RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0);
  tf_adv : RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t3);
  tf_la : 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t3);
  tf_bs : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t3) = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p0)
          \/ RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t3) <=
            RtDeflate14.ls_strstart (RtDeflate14.d_ls t3);
  (* J2-G2 batch: guarded, as MFast1.mt_inv_trip reads it *)
  tf_ms : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t3) ->
          (RtDeflate14.ls_matchstart (RtDeflate14.d_ls t3) = RtDeflate14.ls_matchstart (RtDeflate14.d_ls p0)
           /\ Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls p0))
          \/ 0 <= RtDeflate14.ls_matchstart (RtDeflate14.d_ls t3) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t3);
  tf_pend : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t3) -> 1 <= RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t3);
  tf_ws : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t3) = RtDeflate14.ls_windowsize (RtDeflate14.d_ls p0)
}.

Lemma mt_inv_of_tf_g : forall w m p0 t3,
  mt_inv_g w m p0 -> RiskIface.ms_inv t3 ->
  (Chunk.dg_level (RtDeflate14.d_cfg t3) <= 3 -> RiskIface.ms_fast_inv t3) ->
  (4 <= Chunk.dg_level (RtDeflate14.d_cfg t3) -> RiskIface.ms_slow_inv t3) ->
  trip_facts p0 t3 -> blk_ok t3 -> mt_inv_g w m t3.
Proof.
  intros w m p0 t3 Hm Hms Hf Hs [F W H MA ML PL S A LA B MS P WS] Hbk.
  exact ((mt_inv_trip_g w m) p0 t3 Hm Hms Hf Hs F W H MA ML PL S ltac:(lia) B MS P Hbk).
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma mt_inv_of_tf : forall p0 t3,
  mt_inv p0 -> RiskIface.ms_inv t3 ->
  (Chunk.dg_level (RtDeflate14.d_cfg t3) <= 3 -> RiskIface.ms_fast_inv t3) ->
  (4 <= Chunk.dg_level (RtDeflate14.d_cfg t3) -> RiskIface.ms_slow_inv t3) ->
  trip_facts p0 t3 -> blk_ok t3 -> mt_inv t3.
Proof.
  intros p0 t3 Hp Hms Hf Hs Htf Hbk. apply (mt_inv_of_g_frame p0 t3 Hp); [destruct Htf as [F]; exact F|].
  exact (mt_inv_of_tf_g 15 8 p0 t3 (mt_inv_to_g p0 Hp) Hms Hf Hs Htf Hbk).
Qed.

Lemma fb_lz_of_tf_g : forall w m p0 t3, mt_inv_g w m p0 -> trip_facts p0 t3 -> fb_lz t3.
Proof.
  intros w m p0 t3 Hm [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Epend Ews].
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc. pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  destruct ((mtg_slid _ _) p0 Hm) as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
  (* B4: the block's reach at p0 (was the whole input below 2^32) *)
  pose proof ((mtg_blk_range _ _) p0 Hm) as Hrg. pose proof ((mtg_bs _ _) p0 Hm) as Hbs. pose proof ((mtg_win _ _) p0 Hm) as Hwin.
  pose proof (RiskIface.mi_winsize _ Hms) as Hwz. pose proof (RiskIface.mi_str _ Hms) as Hst. pose proof
    (RiskIface.mi_room _ Hms) as Hrm.
  assert (0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0))) by (unfold Chunk.zlen; lia).
  unfold fb_lz. rewrite F1, Ews. rewrite ((cfg_w_size _ _) _ Hc) in *. gpow.
  split; [lia|]. split; [exact Hwz|]. split; [lia|]. split; [lia|].
  split; [destruct Ebs as [E|E]; [rewrite E|]; gpow; mpow; lia|].
  split; [destruct Ebs as [E|E]; [rewrite E|]; gpow; mpow; lia|].
  intros i Hi. rewrite Ew. apply Hwin. lia.
Qed.
Lemma fb_lz_of_tf : forall p0 t3, mt_inv p0 -> trip_facts p0 t3 -> fb_lz t3.
Proof.
  intros. first [ eapply (fb_lz_of_tf_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (fb_lz_of_tf_g 15 8); via_g_close ].
Qed.

Lemma tf_flush : forall p0 t3 last, trip_facts p0 t3 -> trip_facts p0 (snd (RtDeflate14.flush_block last t3)).
Proof.
  intros p0 t3 last [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Epend Ews].
  destruct (rt_fb_frame last t3) as [[G1 G2 G3 G4 G5] FL].
  constructor; rewrite ?FL; rt_ls; try assumption.
  - constructor; congruence.
  - right. lia.
Qed.

Lemma rt_slow_A_facts_g : forall w m p0,
  mt_inv_g w m p0 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
    ->
  Chunk.MIN_MATCH <= RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) -> RtDeflate14.ls_matchlen (RiskIface.ds_l2 p0) <=
    RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) ->
  trip_facts p0 (snd (rt_slow_A (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0))).
Proof.
  intros w m p0 Hm Hlev Hla1 Hpl3 Hmlpl.
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml0. pose proof (RiskIface.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  destruct ((mtg_slow _ _) p0 Hm Hlev) as [S1 S2]. change Chunk.MIN_MATCH with 3 in *.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change Chunk.MIN_MATCH with 3 in Fml.
  set (l2 := RiskIface.ds_l2 p0) in *.
  assert (Hla2 : RtDeflate14.ls_prevlen l2 - 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) by (rewrite Fpl in *;
    lia).
  unfold rt_slow_A. cbv zeta. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls]. change Chunk.MIN_MATCH with
    3.
  set (mi := RtDeflate14.ls_strstart l2 + RtDeflate14.ls_lookahead l2 - 3).
  set (l3 := RtDeflate14.setL_prevlen (RtDeflate14.ls_prevlen l2 - 2)
               (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l2 - (RtDeflate14.ls_prevlen l2 - 1)) l2)).
  destruct ((rt_dsi_frame_g w m) (Z.to_nat (RtDeflate14.ls_prevlen l3) + 1) (RtDeflate14.d_cfg p0) mi l3
              ltac:(destruct (cfg_geom _ _ _ Hc); lia) ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc) ltac:(subst l3; rt_ls; lia) ltac:(subst l3; rt_ls; lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  assert (E3 : RtDeflate14.ls_window l3 = RtDeflate14.ls_window l2 /\ RtDeflate14.ls_strstart l3 =
    RtDeflate14.ls_strstart l2
               /\ RtDeflate14.ls_lookahead l3 = RtDeflate14.ls_lookahead l2 - (RtDeflate14.ls_prevlen l2 - 1)
               /\ RtDeflate14.ls_matchlen l3 = RtDeflate14.ls_matchlen l2 /\ RtDeflate14.ls_prevlen l3 =
                 RtDeflate14.ls_prevlen l2 - 2
               /\ RtDeflate14.ls_matchstart l3 = RtDeflate14.ls_matchstart l2 /\ RtDeflate14.ls_blockstart l3 =
                 RtDeflate14.ls_blockstart l2
               /\ RtDeflate14.ls_insert l3 = RtDeflate14.ls_insert l2 /\ RtDeflate14.ls_highwater l3 =
                 RtDeflate14.ls_highwater l2
               /\ RtDeflate14.ls_windowsize l3 = RtDeflate14.ls_windowsize l2)
    by (subst l3; rt_ls; repeat split; reflexivity).
  destruct E3 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  constructor; cbn [fst snd RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
    RtDeflate14.setD_ts]; rt_ls;
    rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7, ?B8, ?B9, ?B10, ?B11, ?B12;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10;
    rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl; try reflexivity; try lia.
  all: first [ constructor; reflexivity | left; reflexivity
             | (intros Hq; first [ exfalso; change Chunk.MIN_MATCH with 3 in Hq; lia
                                | destruct Fms as [[M1 M2]|M];
                                  [left; split; [exact M1 | exact (M2 Hq)] | right; lia] ]) ].
Qed.
Lemma rt_slow_A_facts : forall p0,
  mt_inv p0 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  Chunk.MIN_MATCH <= RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) -> RtDeflate14.ls_matchlen (RiskIface.ds_l2 p0) <=
    RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) ->
  trip_facts p0 (snd (rt_slow_A (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0))).
Proof.
  intros. first [ eapply (rt_slow_A_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_slow_A_facts_g 15 8); via_g_close ].
Qed.

Lemma rt_slow_B_facts_g : forall w m p0,
  mt_inv_g w m p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) <> 0 ->
  trip_facts p0 (rt_slow_B_state (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros w m p0 Hm Hla1 Hma2.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml0. pose proof (RiskIface.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  pose proof ((mtg_ma _ _) p0 Hm) as Hma0.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change Chunk.MIN_MATCH with 3 in Fml.
  set (l2 := RiskIface.ds_l2 p0) in *.
  assert (Hma : RtDeflate14.ls_matchavail l2 = 1 /\ 1 <= RtDeflate14.ls_strstart l2) by (rewrite Fma, Fss; lia).
  unfold rt_slow_B_state. cbv zeta. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls RtDeflate14.d_ts].
  set (tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1)) (Chunk.dg_sym_end
    (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0)).
  destruct (fst tt).
  - destruct (rt_fbo_frame 0 (RtDeflate14.setD_ts (snd tt) (RtDeflate14.setD_ls l2 p0))) as [[G1 G2 G3 G4 G5] FL].
    cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_strm RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setD_ts] in G1, G2, G3, G4, G5, FL.
    constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
      RtDeflate14.setD_ts]; rewrite ?FL; rt_ls;
      rewrite ?G1, ?G2, ?G3, ?G4, ?G5; rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl;
      try reflexivity; try lia.
    all: first [ constructor; assumption | destruct Fml as [M|M]; lia
               | (intros Hq; first [ exfalso; change Chunk.MIN_MATCH with 3 in Hq; lia
                                | destruct Fms as [[M1 M2]|M];
                                  [left; split; [exact M1 | exact (M2 Hq)] | right; lia] ]) ].
  - constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
    RtDeflate14.setD_ts]; rt_ls;
      rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl; try reflexivity; try lia.
    all: first [ constructor; reflexivity | destruct Fml as [M|M]; lia
               | (intros Hq; first [ exfalso; change Chunk.MIN_MATCH with 3 in Hq; lia
                                | destruct Fms as [[M1 M2]|M];
                                  [left; split; [exact M1 | exact (M2 Hq)] | right; lia] ]) ].
Qed.
Lemma rt_slow_B_facts : forall p0,
  mt_inv p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) <> 0 ->
  trip_facts p0 (rt_slow_B_state (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros. first [ eapply (rt_slow_B_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_slow_B_facts_g 15 8); via_g_close ].
Qed.

Lemma rt_slow_C_facts_g : forall w m p0,
  mt_inv_g w m p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  trip_facts p0 (rt_slow_C (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros w m p0 Hm Hla1.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml0. pose proof (RiskIface.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change Chunk.MIN_MATCH with 3 in Fml.
  set (l2 := RiskIface.ds_l2 p0) in *.
  unfold rt_slow_C. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls].
  constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
    RtDeflate14.setD_ts]; rt_ls;
    rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl; try reflexivity; try lia.
  all: first [ constructor; reflexivity | destruct Fml as [M|M]; lia
             | (intros Hq; first [ exfalso; change Chunk.MIN_MATCH with 3 in Hq; lia
                                | destruct Fms as [[M1 M2]|M];
                                  [left; split; [exact M1 | exact (M2 Hq)] | right; lia] ]) ].
Qed.
Lemma rt_slow_C_facts : forall p0,
  mt_inv p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  trip_facts p0 (rt_slow_C (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros. first [ eapply (rt_slow_C_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_slow_C_facts_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  B4: the block's reach across a slow trip                              *)
(* ------------------------------------------------------------------------- *)

(** Either no flush inside the trip (the block start stays; the [strstart] advance is paid by the symbols tallied
    and the pending flag, S5's [xr_ext] step), or a flush inside it (branch B's FLUSH_BLOCK_ONLY before the
    [strstart] bump, or the flush after branch A): no symbol since, and at most the pending byte past the block
    start. *)
Definition trip_blk (p0 t3 : RtDeflate14.DSt) : Prop :=
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t3) = RtDeflate14.ls_windowsize (RtDeflate14.d_ls p0)
  /\ ((RtDeflate14.ls_blockstart (RtDeflate14.d_ls t3) = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p0)
       /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t3) - RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) +
         RtDeflate14.ls_matchavail (RtDeflate14.d_ls p0)
          <= 86 * (PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) - PngModel.Trees.ts_symnext (RtDeflate14.d_ts p0)) +
            RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3))
      \/ (PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) = 0
          /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t3) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t3) <=
            RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3))).

Lemma blk_ok_of_trip : forall w m p0 t3, mt_inv_g w m p0 -> trip_blk p0 t3 ->
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) <= 3 * 2 ^ 15 -> 0 <= RtDeflate14.ls_matchavail (RtDeflate14.d_ls
    t3) -> blk_ok t3.
Proof.
  intros w m p0 t3 Hm [Ws [[Bs Adv]|[S0 B]]] Sb Ma.
  - exact ((blk_ok_trip w m) p0 t3 Hm Ws Sb Bs Adv).
  - pose proof (RiskIface.mi_winsize _ ((mtg_ms _ _) p0 Hm)) as Wz. pose proof (RiskIface.mi_wsize _ ((mtg_ms _ _) p0
    Hm)) as Wsz.
    apply blk_ok_flushed; [exact S0 | lia | exact B].
Qed.

Lemma tb_flush : forall p0 t3 last, trip_blk p0 t3 -> 0 <= RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3) ->
  trip_blk p0 (snd (RtDeflate14.flush_block last t3)).
Proof.
  intros p0 t3 last [Ws _] Ma.
  destruct (rt_fb_frame last t3) as [_ FL]. pose proof (rt_fb_symnext last t3) as FS.
  unfold trip_blk. rewrite FL, FS. rt_ls. split; [exact Ws|]. right. split; [reflexivity | lia].
Qed.

(** Branch A: one match tallied, [prev_length - 1 <= 257] bytes, the pending flag cleared. *)
Lemma rt_slow_A_blk_g : forall w m p0,
  mt_inv_g w m p0 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
    ->
  Chunk.MIN_MATCH <= RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) -> RtDeflate14.ls_matchlen (RiskIface.ds_l2 p0) <=
    RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0) ->
  trip_blk p0 (snd (rt_slow_A (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0))).
Proof.
  intros w m p0 Hm Hlev Hla1 Hpl3 Hmlpl.
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml0. pose proof (RiskIface.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  pose proof ((mtg_ma _ _) p0 Hm) as Hma0.
  destruct ((mtg_slow _ _) p0 Hm Hlev) as [S1 S2]. change Chunk.MIN_MATCH with 3 in *.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change Chunk.MIN_MATCH with 3 in Fml.
  set (l2 := RiskIface.ds_l2 p0) in *.
  assert (Hla2 : RtDeflate14.ls_prevlen l2 - 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) by (rewrite Fpl in *;
    lia).
  unfold rt_slow_A. cbv zeta. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls]. change Chunk.MIN_MATCH with
    3.
  set (mi := RtDeflate14.ls_strstart l2 + RtDeflate14.ls_lookahead l2 - 3).
  set (l3 := RtDeflate14.setL_prevlen (RtDeflate14.ls_prevlen l2 - 2)
               (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l2 - (RtDeflate14.ls_prevlen l2 - 1)) l2)).
  destruct ((rt_dsi_frame_g w m) (Z.to_nat (RtDeflate14.ls_prevlen l3) + 1) (RtDeflate14.d_cfg p0) mi l3
              ltac:(destruct (cfg_geom _ _ _ Hc); lia) ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc) ltac:(subst l3; rt_ls; lia) ltac:(subst l3; rt_ls; lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  assert (E3 : RtDeflate14.ls_strstart l3 = RtDeflate14.ls_strstart l2 /\ RtDeflate14.ls_prevlen l3 =
    RtDeflate14.ls_prevlen l2 - 2
               /\ RtDeflate14.ls_blockstart l3 = RtDeflate14.ls_blockstart l2 /\ RtDeflate14.ls_windowsize l3 =
                 RtDeflate14.ls_windowsize l2)
    by (subst l3; rt_ls; repeat split; reflexivity).
  destruct E3 as (E1 & E2 & E3 & E4).
  unfold trip_blk. cbn [fst snd RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_ts]. rt_ls.
  rewrite tally_dist_symnext. cbn [RtDeflate14.d_ts RtDeflate14.setD_ls].
  split; [lia|]. left. split; lia.
Qed.

(** Branch B: one literal tallied, one byte, the flag kept at 1; a full buffer flushes before the byte. *)
Lemma rt_slow_B_blk_g : forall w m p0,
  mt_inv_g w m p0 -> RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) <> 0 ->
  trip_blk p0 (rt_slow_B_state (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros w m p0 Hm Hma2.
  pose proof ((mtg_ma _ _) p0 Hm) as Hma0.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  set (l2 := RiskIface.ds_l2 p0) in *.
  assert (Hma : RtDeflate14.ls_matchavail l2 = 1) by (rewrite Fma in *; lia).
  unfold rt_slow_B_state. cbv zeta. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls RtDeflate14.d_ts].
  set (tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1)) (Chunk.dg_sym_end
    (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0)).
  assert (Tsym : PngModel.Trees.ts_symnext (snd tt) = PngModel.Trees.ts_symnext (RtDeflate14.d_ts p0) + 3) by (subst tt;
    apply tally_lit_symnext).
  destruct (fst tt).
  - destruct (rt_fbo_frame 0 (RtDeflate14.setD_ts (snd tt) (RtDeflate14.setD_ls l2 p0))) as [_ FL].
    pose proof (rt_fbo_symnext 0 (RtDeflate14.setD_ts (snd tt) (RtDeflate14.setD_ls l2 p0))) as FS.
    cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_strm RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setD_ts] in FL.
    unfold trip_blk. cbn [RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls]. rt_ls. rewrite FL. rt_ls. rewrite FS.
    split; [lia|]. right. split; [reflexivity | lia].
  - unfold trip_blk. cbn [RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_ts]. rt_ls. rewrite
    Tsym.
    split; [lia|]. left. split; lia.
Qed.

(** Branch C: no tally, one byte, the flag raised from 0 to 1. *)
Lemma rt_slow_C_blk_g : forall w m p0,
  mt_inv_g w m p0 -> RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) = 0 ->
  trip_blk p0 (rt_slow_C (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)).
Proof.
  intros w m p0 Hm Hma2.
  destruct ((rt_ds_l2_facts_g w m) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  set (l2 := RiskIface.ds_l2 p0) in *.
  unfold rt_slow_C, trip_blk. cbn [RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls]. rt_ls.
  split; [lia|]. left. split; lia.
Qed.
