(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallM5T — J2-M5: deflate()'s top function between calls at every flush gzio passes (Z_NO_FLUSH,
      Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK), levels 1-9 (            ,           ; WIP)

    [m2_call_r2]: M4b_call_r2 (IRelCallR2) with the flush widened to the six values.  The proof is IRelCallT's with
    the driver [br_blocks_all] (IRelCallD's at Z_NO_FLUSH / Z_FINISH, IRelCallM5D's at the markers) and S5's unfolding
    for any flush in [0, Z_BLOCK].  At FINISH_STATE a marker flush is Z_STREAM_ERROR on both sides.
    r1 (                 ): IRelCallM5D's Z_FULL_FLUSH reset arm is closed over a state predicate [bsI] whose
    block_done dispatch returns have [matchavail = 0] (                      items 1-2: rt_ma0 placement (b),
    bd_sym at the dispatch return).  Section [M5Bs] states the call over such a [bsI], kept by set_last_flush,
    flush_pending and the zlib / gzip headers.  The instance with             's [RtParamsBs.bs_inv] (none of
    those writes touches cfg, ls or sym_next) is IRelCallM5B, built once RtParamsBs builds. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallM5P.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallB Core.Bridge.IRelCallF Core.Bridge.IRelCallD Core.Bridge.IRelCallT
  Core.Bridge.IRelCallR2 Core.Bridge.IRelCallM5R Core.Bridge.IRelCallM5D Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader
  Core.Bridge.DEmit.BrDeflate Core.Bridge.DEmit.BrDeflateGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The six flush values gzio passes. *)
Definition m2f (f : Z) : Prop := f = Z_NO_FLUSH \/ f = Z_FINISH \/ mk_flush f.

Lemma m2f_range : forall f, m2f f -> 0 <= f <= Z_BLOCK.
Proof. intros f [->|[->|[->|[->|[->| ->]]]]]; cbv [Z_NO_FLUSH Z_FINISH Z_BLOCK]; lia. Qed.

Lemma s5_core_eq_g : forall s flush,
  ubsan_halts.Z.Deflate.deflateStateCheck s = false -> 0 <= flush <= Z_BLOCK ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) <> 0 ->
  ubsan_halts.Z.Deflate.deflate_core s flush
  = if Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH) then ubsan_halts.Z.Deflate.err_return s Z_STREAM_ERROR
    else
    let s0 := ubsan_halts.Z.DeflateState.set_last_flush s flush in
    if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_pending s0) 0) then
      let s1 := ubsan_halts.Z.DeflateLz.flush_pending s0 in
      if Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0 then
        (ubsan_halts.Z.DeflateState.set_last_flush s1 (-1), Z_OK) else s5_body s1 flush
    else if Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0)) 0 && Z.leb
      (ubsan_halts.Z.Deflate.RANK flush) (ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
            && negb (Z.eqb flush Z_FINISH)
    then ubsan_halts.Z.Deflate.err_return s0 Z_BUF_ERROR
    else s5_body s0 flush.
Proof.
  intros s flush Hc Hf Ha.
  assert (E1 : (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) = false) by (apply
    Z.eqb_neq; exact Ha).
  assert (E2 : Z.ltb Z_BLOCK flush = false) by (apply Z.ltb_ge; lia).
  assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
  unfold ubsan_halts.Z.Deflate.deflate_core. rewrite Hc, E1, E2, E3. cbn [orb].
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)); [reflexivity|].
  cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Section M5Bs.

(** IRelCallM5D's [bsI] / [bs_disp_ma], kept by the writes deflate() makes before its block driver. *)
Variable bsI : RtDeflate14.DSt -> Prop.
Hypothesis bs_disp_ma : forall flush t sa, bsI t -> RtDeflate14.dispatch flush t = (RtDeflate14.BlockDone, sa) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls sa) = 0.
Hypothesis bsI_lastflush : forall f t, bsI t -> bsI (RtDeflate14.setD_lastflush f t).
Hypothesis bsI_fp : forall t, bsI t -> bsI (RtDeflate14.flush_pending t).
Hypothesis bsI_zhdr : forall t, bsI t -> bsI (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)).
Hypothesis bsI_ghdr : forall t, bsI t -> bsI (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)).

(** B3 (raw, wrap 0): INIT_STATE goes to BUSY_STATE with no header. *)
Hypothesis bsI_status : forall t, bsI t -> bsI (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t).

(** The driver at any of the six flushes; at FINISH_STATE only Z_FINISH reaches it. *)
(** The driver at any of the six flushes; at FINISH_STATE only Z_FINISH reaches it. *)
Lemma br_blocks_all_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  m2f flush -> dst_rel s t pre_out pre_in -> mt_inv_g w m t -> bsI t -> em_inv_w s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH) ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (s5_tail s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush [H0|[H4|Hm]] Hrel Hmt Hbsi He Hl1 Hfin.
  - exact ((br_blocks_g_g w m EP) s t pre_out pre_in flush (or_introl H0) Hrel Hmt He Hl1).
  - exact ((br_blocks_g_g w m EP) s t pre_out pre_in flush (or_intror H4) Hrel Hmt He Hl1).
  - apply (br_blocks_mk_g bsI bs_disp_ma w m EP s t pre_out pre_in flush Hm Hrel Hmt Hbsi He Hl1).
    intros E. apply Hfin in E. subst flush. destruct Hm as [F|[F|[F|F]]]; discriminate F.
Qed.
(* Proved directly: as a corollary it would close over the section hypothesis bsI_status the merge adds. *)
Lemma br_blocks_all : forall s t pre_out pre_in flush,
  m2f flush -> dst_rel s t pre_out pre_in -> mt_inv t -> bsI t -> em_inv s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH) ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_tail s flush)).
Proof.
  intros s t pre_out pre_in flush [H0|[H4|Hm]] Hrel Hmt Hbsi He Hl1 Hfin.
  - exact (br_blocks_g s t pre_out pre_in flush (or_introl H0) Hrel Hmt He Hl1).
  - exact (br_blocks_g s t pre_out pre_in flush (or_intror H4) Hrel Hmt He Hl1).
  - apply (br_blocks_mk bsI bs_disp_ma s t pre_out pre_in flush Hm Hrel Hmt Hbsi He Hl1).
    intros E. apply Hfin in E. subst flush. destruct Hm as [F|[F|[F|F]]]; discriminate F.
Qed.

Lemma m2_body_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> bsI t -> em_inv_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate_body flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (s5_body s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hst Hfin Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  (* B3: raw (wrap 0) leaves INIT_STATE for BUSY_STATE with no header; the other arms read no wrap *)
  unfold s5_body, RtDeflate14.deflate_body.
  rewrite Hai, <- Hstat, Hwrap.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change RtDeflate14.INIT_STATE with
    ubsan_halts.Z.DeflateState.INIT_STATE.
  change RtDeflate14.GZIP_STATE with ubsan_halts.Z.DeflateState.GZIP_STATE.
  try rewrite !andb_false_r.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) 0)) eqn:Ef.
  { exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg_g _ _ (em_core_b_of_g s He))]. }
  cbv beta iota zeta.
  try rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with true.
      cbv beta iota zeta.
    destruct (Z.eqb_spec (RtDeflate14.d_wrap t) 0) as [Wz|Wz]; cbn [andb]; cbv beta iota zeta.
    * (* B3, raw (wrap 0): BUSY_STATE with no header, then the block driver *)
      assert (Hrel' : dst_rel (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)
        (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t) pre_out pre_in)
        by exact (dst_rel_set_status s t pre_out pre_in ubsan_halts.Z.DeflateState.BUSY_STATE RtDeflate14.BUSY_STATE
          eq_refl Hrel).
      assert (Hmt' : mt_inv_g w m (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t))
        by exact ((mt_inv_set_status_g w m) t RtDeflate14.BUSY_STATE Hmt).
      assert (He' : em_inv_w (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)).
      { pose proof He as [Hc _].
        exact (em_inv_of_b_drained_g _ (em_core_b_set_status_g _ _ (em_core_b_of_g _ He)) (ecw_pending _ Hc)). }
      change (ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateState.set_status s
        ubsan_halts.Z.DeflateState.BUSY_STATE)) with ubsan_halts.Z.DeflateState.BUSY_STATE.
      change (RtDeflate14.d_status (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t)) with RtDeflate14.BUSY_STATE.
      change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false. change
        (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false.
      change (Z.eqb RtDeflate14.BUSY_STATE RtDeflate14.INIT_STATE) with false. change (Z.eqb RtDeflate14.BUSY_STATE
        RtDeflate14.GZIP_STATE) with false.
      cbv beta iota zeta.
      apply ((br_blocks_all_g w m EP) _ _ pre_out pre_in flush Hfl Hrel' Hmt' (bsI_status t Hbsi) He'
               ltac:(exact Hl1)).
      intros F; discriminate F.
    * (* zlib (wrap 1): the header *)
    try rewrite <- Hstat. rewrite ?Ei. try change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_g_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt_inv_g_frame w m) t (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) F1 F2 F3 F4 F5 F6
      (eq_trans (flush_pending_symnext _) (zlib_header_symnext t)) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt_inv_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained_g _ Hb2 Enz) as He2.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
        false. cbv beta iota.
      apply ((br_blocks_all_g w m EP) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 (bsI_zhdr t Hbsi) He2
               ltac:(rewrite F1; exact Hl1)).
      rewrite Hbusy. intros F; discriminate F.
  - (* BUSY_STATE *)
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Eb; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Eb; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Eb. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Eb. try change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false. cbv beta
      iota.
    exact ((br_blocks_all_g w m EP) s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hl1 Hfin).
  - (* FINISH_STATE: only Z_FINISH *)
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Efs; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Efs; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Efs. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with
      false. cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Efs. try change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false. cbv beta
      iota.
    exact ((br_blocks_all_g w m EP) s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hl1 Hfin).
  - (* GZIP_STATE (statement r3, wrap 2, gzhead = Z_NULL): the gzip header, then the block driver *)
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Egz; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Egz; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Egz. change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Egz. try change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with true. cbv beta iota
      zeta.
    pose proof (pair_gzip_header_g_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt_inv_g_frame w m) t (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) F1 F2 F3 F4 F5 F6
      (eq_trans (flush_pending_symnext _) eq_refl) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt_inv_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained_g _ Hb2 Enz) as He2.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E.
        destruct (rt_flush_pending_frame (RtDeflate14.gzip_header t)) as (_ & R2 & _). rewrite R2. reflexivity. }
      apply ((br_blocks_all_g w m EP) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 (bsI_ghdr t Hbsi) He2
               ltac:(rewrite F1; exact Hl1)).
      rewrite Hbusy. intros F; discriminate F.
Qed.
(* Proved directly: as a corollary it would close over the section hypothesis bsI_status the merge adds. *)
Lemma m2_body : forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt_inv t -> bsI t -> em_inv s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate_body flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_body s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hst Hfin Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof (mt_wrap _ Hmt) as Hw1.
  assert (Hw0 : Z.eqb (ubsan_halts.Z.DeflateState.ds_wrap s) 0 = false) by (rewrite Hwrap; destruct Hw1 as [E|E];
    rewrite E; reflexivity).  assert (Hw1' : Z.eqb (RtDeflate14.d_wrap t) 0 = false) by (destruct Hw1 as [E|E]; rewrite
    E; reflexivity).
  unfold s5_body, RtDeflate14.deflate_body.
  rewrite Hai, <- Hstat, Hw0, Hw1'.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change RtDeflate14.INIT_STATE with
    ubsan_halts.Z.DeflateState.INIT_STATE.
  change RtDeflate14.GZIP_STATE with ubsan_halts.Z.DeflateState.GZIP_STATE.
  rewrite !andb_false_r.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) 0)) eqn:Ef.
  { exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg _ _ (em_core_b_of s He))]. }
  cbv beta iota zeta.
  rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with true.
      cbv beta iota zeta.
    pose proof (pair_zlib_header_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt_inv_frame t (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) F1 F2 F3 F4 F5 F6 (eq_trans
      (flush_pending_symnext _) (zlib_header_symnext t)) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained _ Hb2 Enz) as He2.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
        false. cbv beta iota.
      apply (br_blocks_all s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 (bsI_zhdr t Hbsi) He2
               ltac:(rewrite F1; exact Hl1)).
      rewrite Hbusy. intros F; discriminate F.
  - (* BUSY_STATE *)
    rewrite Eb. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbv beta iota zeta.
    rewrite Eb. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false.
      cbv beta iota.
    exact (br_blocks_all s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hl1 Hfin).
  - (* FINISH_STATE: only Z_FINISH *)
    rewrite Efs. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with
      false. cbv beta iota zeta.
    rewrite Efs. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
      false. cbv beta iota.
    exact (br_blocks_all s t pre_out pre_in flush Hfl Hrel Hmt Hbsi He Hl1 Hfin).
  - (* GZIP_STATE (statement r3, wrap 2, gzhead = Z_NULL): the gzip header, then the block driver *)
    rewrite Egz. change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbv beta iota zeta.
    rewrite Egz. change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with true.
      cbv beta iota zeta.
    pose proof (pair_gzip_header_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt_inv_frame t (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) F1 F2 F3 F4 F5 F6 (eq_trans
      (flush_pending_symnext _) eq_refl) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained _ Hb2 Enz) as He2.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E.
        destruct (rt_flush_pending_frame (RtDeflate14.gzip_header t)) as (_ & R2 & _). rewrite R2. reflexivity. }
      apply (br_blocks_all s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 (bsI_ghdr t Hbsi) He2
               ltac:(rewrite F1; exact Hl1)).
      rewrite Hbusy. intros F; discriminate F.
Qed.

Theorem m2_call_l19_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> bsI t -> em_core_b_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush Hfl Hrel Hmt Hbsi Hb Hst Hao Hl1.
  pose proof (m2f_range _ Hfl) as Hr.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false).
  { unfold ubsan_halts.Z.Deflate.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
  assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)) eqn:Efin.
  { exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg_g _ _ Hb)]. }
  assert (Hfin : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH).
  { intros E. rewrite E in Efin. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE
    ubsan_halts.Z.DeflateState.FINISH_STATE) with true in Efin.
    cbn [andb] in Efin. apply negb_false_iff, Z.eqb_eq in Efin. exact Efin. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof ((mt_inv_set_lastflush_g w m) t flush Hmt) as Hmt0.
  pose proof (bsI_lastflush flush t Hbsi) as Hbsi0.
  pose proof (em_core_b_set_last_flush_g s flush Hb) as Hb0.
  set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s flush) in *. set (t0 := RtDeflate14.setD_lastflush flush t) in
    *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
  - destruct (em_core_b_facts_g s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b_fp_g s0 Hb0) as Hb1.
    destruct (rt_flush_pending_frame t0) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    pose proof ((mt_inv_g_frame w m) t0 (RtDeflate14.flush_pending t0) R1 R4 R5 R6 R7 R8 (flush_pending_symnext t0)
      Hmt0) as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt_inv_set_lastflush_g w m) _ (-1) Hmt1) | exact (em_core_b_set_last_flush_g _ (-1) Hb1)].
    + destruct F2 as (G1 & _ & G3 & _).
      destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
      assert (Hp1 : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s0) = 0) by exact
        (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
      assert (Est1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.ds_status s).
      { rewrite flush_pending_shape. bw6_fields. unfold s0. autorewrite with s5f_last_flush. reflexivity. }
      assert (Hst1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.INIT_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.FINISH_STATE \/ ubsan_halts.Z.DeflateState.ds_status
                       (ubsan_halts.Z.DeflateLz.flush_pending s0) = ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite
                       Est1; exact Hst).
      assert (Hfin1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH)
        by (rewrite Est1; exact Hfin).
      assert (Hl1' : 1 <= Chunk.dg_level (RtDeflate14.d_cfg (RtDeflate14.flush_pending t0))) by (rewrite R1; exact Hl1).
      exact ((m2_body_g w m EP) _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 (bsI_fp t0 Hbsi0) (em_inv_of_b_drained_g _ Hb1 Hp1)
               Hst1 Hfin1 Hl1').
  - apply negb_false_iff, Z.eqb_eq in Ep.
    pose proof (em_inv_of_b_drained_g _ Hb0 Ep) as He0.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RtDeflate14.RANK with ubsan_halts.Z.Deflate.RANK.
    destruct ((ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0) =? 0) &&
      (ubsan_halts.Z.Deflate.RANK flush <=? ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (em_core_b_msg_g _ _ Hb0)].
    + assert (Est0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.ds_status s) by (unfold s0;
      autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.INIT_STATE \/
        ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE \/
                       ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite
                       Est0; exact Hst).
      assert (Hfin0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush =
        Z_FINISH) by (rewrite Est0; exact Hfin).
      exact ((m2_body_g w m EP) _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 Hbsi0 He0 Hst0 Hfin0 Hl1).
Qed.
(* Proved directly: as a corollary it would close over the section hypothesis bsI_status the merge adds. *)
Theorem m2_call_l19 : forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt_inv t -> bsI t -> em_core_b s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hmt Hbsi Hb Hst Hao Hl1.
  pose proof (m2f_range _ Hfl) as Hr.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false).
  { unfold ubsan_halts.Z.Deflate.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
  assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)) eqn:Efin.
  { exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg _ _ Hb)]. }
  assert (Hfin : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH).
  { intros E. rewrite E in Efin. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE
    ubsan_halts.Z.DeflateState.FINISH_STATE) with true in Efin.
    cbn [andb] in Efin. apply negb_false_iff, Z.eqb_eq in Efin. exact Efin. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof (mt_inv_set_lastflush t flush Hmt) as Hmt0.
  pose proof (bsI_lastflush flush t Hbsi) as Hbsi0.
  pose proof (em_core_b_set_last_flush s flush Hb) as Hb0.
  set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s flush) in *. set (t0 := RtDeflate14.setD_lastflush flush t) in
    *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
  - destruct (em_core_b_facts s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b_fp s0 Hb0) as Hb1.
    destruct (rt_flush_pending_frame t0) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    pose proof (mt_inv_frame t0 (RtDeflate14.flush_pending t0) R1 R4 R5 R6 R7 R8 (flush_pending_symnext t0) Hmt0) as
      Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt1) | exact (em_core_b_set_last_flush _ (-1) Hb1)].
    + destruct F2 as (G1 & _ & G3 & _).
      destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
      assert (Hp1 : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s0) = 0) by exact
        (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
      assert (Est1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.ds_status s).
      { rewrite flush_pending_shape. bw6_fields. unfold s0. autorewrite with s5f_last_flush. reflexivity. }
      assert (Hst1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.INIT_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.FINISH_STATE \/ ubsan_halts.Z.DeflateState.ds_status
                       (ubsan_halts.Z.DeflateLz.flush_pending s0) = ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite
                       Est1; exact Hst).
      assert (Hfin1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.FINISH_STATE -> flush = Z_FINISH)
        by (rewrite Est1; exact Hfin).
      assert (Hl1' : 1 <= Chunk.dg_level (RtDeflate14.d_cfg (RtDeflate14.flush_pending t0))) by (rewrite R1; exact Hl1).
      exact (m2_body _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 (bsI_fp t0 Hbsi0) (em_inv_of_b_drained _ Hb1 Hp1)
               Hst1 Hfin1 Hl1').
  - apply negb_false_iff, Z.eqb_eq in Ep.
    pose proof (em_inv_of_b_drained _ Hb0 Ep) as He0.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RtDeflate14.RANK with ubsan_halts.Z.Deflate.RANK.
    destruct ((ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0) =? 0) &&
      (ubsan_halts.Z.Deflate.RANK flush <=? ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (em_core_b_msg _ _ Hb0)].
    + assert (Est0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.ds_status s) by (unfold s0;
      autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.INIT_STATE \/
        ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE \/
                       ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite
                       Est0; exact Hst).
      assert (Hfin0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE -> flush =
        Z_FINISH) by (rewrite Est0; exact Hfin).
      exact (m2_body _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 Hbsi0 He0 Hst0 Hfin0 Hl1).
Qed.

(** From the after-trailer state: a marker flush meets FINISH_STATE (Z_STREAM_ERROR); Z_NO_FLUSH / Z_FINISH are
    IRelCallT's [m4b_call_fin]. *)
(** From the after-trailer state: a marker flush meets FINISH_STATE (Z_STREAM_ERROR); Z_NO_FLUSH / Z_FINISH are
    IRelCallT's [m4b_call_fin_g]. *)
Theorem m2_call_fin_g : forall w m s t pre_out pre_in flush,
  m2f flush -> dst_rel s t pre_out pre_in -> fin_inv_g w m t -> em_core_b_w s -> 0 <
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros w m s t pre_out pre_in flush [H0|[H4|Hm]] Hrel Hfin Hb Hao.
  - exact ((m4b_call_fin_g w m) s t pre_out pre_in flush (or_introl H0) Hrel Hfin Hb Hao).
  - exact ((m4b_call_fin_g w m) s t pre_out pre_in flush (or_intror H4) Hrel Hfin Hb Hao).
  - pose proof Hfin as (Fw & Fst & Fla & Fmt).
    pose proof (m2f_range flush (or_intror (or_intror Hm))) as Hr.
    destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
    assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
      exact Fst).
    assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false) by (unfold ubsan_halts.Z.Deflate.deflateStateCheck;
      rewrite Hs0; reflexivity).
    rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
    assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
    assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
    assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
    unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
    rewrite Fst, Hs0.
    assert (Ef : (flush =? Z_FINISH) = false) by (apply Z.eqb_neq; destruct Hm as [->|[->|[->| ->]]]; discriminate).
    change Base.Z_FINISH with Z_FINISH. rewrite Ef.
    change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.FINISH_STATE) with true. change
      (Z.eqb RtDeflate14.FINISH_STATE RtDeflate14.FINISH_STATE) with true.
    cbn [andb negb].
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (em_core_b_msg_g _ _ Hb)].
Qed.
(* Proved directly: as a corollary it would close over the section hypothesis bsI_status the merge adds. *)
Theorem m2_call_fin : forall s t pre_out pre_in flush,
  m2f flush -> dst_rel s t pre_out pre_in -> fin_inv t -> em_core_b s -> 0 < ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush [H0|[H4|Hm]] Hrel Hfin Hb Hao.
  - exact (m4b_call_fin s t pre_out pre_in flush (or_introl H0) Hrel Hfin Hb Hao).
  - exact (m4b_call_fin s t pre_out pre_in flush (or_intror H4) Hrel Hfin Hb Hao).
  - pose proof Hfin as (Fw & Fst & Fla & Fmt).
    pose proof (m2f_range flush (or_intror (or_intror Hm))) as Hr.
    destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
    assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
      exact Fst).
    assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false) by (unfold ubsan_halts.Z.Deflate.deflateStateCheck;
      rewrite Hs0; reflexivity).
    rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
    assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
    assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
    assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
    unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
    rewrite Fst, Hs0.
    assert (Ef : (flush =? Z_FINISH) = false) by (apply Z.eqb_neq; destruct Hm as [->|[->|[->| ->]]]; discriminate).
    change Base.Z_FINISH with Z_FINISH. rewrite Ef.
    change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.FINISH_STATE) with true. change
      (Z.eqb RtDeflate14.FINISH_STATE RtDeflate14.FINISH_STATE) with true.
    cbn [andb negb].
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (em_core_b_msg _ _ Hb)].
Qed.

(** M4b_call_r2 widened to the six flush values (PROPOSED J2-M5 statement), as stated: no level premise. *)
(** M4b_call_r2_g widened to the six flush values (PROPOSED J2-M5 statement), as stated: no level premise. *)
Definition M5_call_r2_g (w m : Z) : Prop :=
  forall s t pre_out pre_in flush,
    m2f flush ->
    dst_rel s t pre_out pre_in -> (mt_inv_g w m t \/ fin_inv_g w m t) -> bsI t -> em_core_b_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Definition M5_call_r2 : Prop :=
  forall s t pre_out pre_in flush,
    m2f flush ->
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> bsI t -> em_core_b s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Theorem m5_call_r2_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> (M5_call_r2_g w m).
Proof using bsI bs_disp_ma bsI_lastflush bsI_fp bsI_zhdr bsI_ghdr bsI_status.
  intros w m EP s t pre_out pre_in flush Hfl Hrel [Hmt|Hfin] Hbsi Hb Hst Hao _.
  - destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    pose proof (em_core_b_level_g s Hb) as Hl.
    exact ((m2_call_l19_g w m EP) s t pre_out pre_in flush Hfl Hrel Hmt Hbsi Hb Hst Hao ltac:(rewrite <- Hlev; lia)).
  - exact ((m2_call_fin_g w m) s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao).
Qed.
(* Proved directly: as a corollary it would close over the section hypothesis bsI_status the merge adds. *)
Theorem m5_call_r2 : M5_call_r2.
Proof using bsI bs_disp_ma bsI_lastflush bsI_fp bsI_zhdr bsI_ghdr.
  intros s t pre_out pre_in flush Hfl Hrel [Hmt|Hfin] Hbsi Hb Hst Hao _.
  - destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    pose proof (em_core_b_level s Hb) as Hl.
    exact (m2_call_l19 s t pre_out pre_in flush Hfl Hrel Hmt Hbsi Hb Hst Hao ltac:(rewrite <- Hlev; lia)).
  - exact (m2_call_fin s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao).
Qed.

End M5Bs.
