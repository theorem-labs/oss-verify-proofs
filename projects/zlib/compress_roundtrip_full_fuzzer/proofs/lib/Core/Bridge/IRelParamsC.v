(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelParamsC — J2-M6 piece C: deflate(Z_BLOCK) at level 0 between calls (pc-inflate,           )

    deflateParams' internal flush at level 0.  The level-0 siblings of IRelCallL0T's driver, body and call, at
    Z_BLOCK:
    - [br_dispatch0g]: the level-0 dispatch at ANY flush (DStoredL0.st_deflate_stored_l0g);
    - [br_blocks_l0b]: the block driver at Z_BLOCK.  block_done writes no marker at Z_BLOCK, only the flush; the
      finish arms are handled as written (deflate_stored never takes them below Z_FINISH);
    - [m4b_body_l0b], [m4b_call_mt0b], [m4b_call_fin0b]: the body and the call from either level-0 form.
    The relation is M4 r3's (rt_bi's level-0 forms, em_core_b0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStTripG
  Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTailG Core.Bridge.DEmit.DStored
  Core.Bridge.DEmit.DStoredIface Core.Bridge.DEmit.DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallM5P Core.Bridge.IRelCallD Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1CoroKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallB Core.Bridge.IRelCallF Core.Bridge.IRelCallT Core.Bridge.IRelCallR2
  Core.Bridge.IRelCallM5R Core.Bridge.IRelCallM5D Core.Bridge.IRelCallM5T Core.Bridge.IRelCallL0
  Core.Bridge.IRelCallL0K Core.Bridge.IRelCallL0H Core.Bridge.IRelCallL0T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DStoredL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrDeflate
  Core.Bridge.DEmit.BrDeflateGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The dispatch at level 0, any flush                                    *)
(* ------------------------------------------------------------------------- *)

Theorem br_dispatch0g_g : forall w m s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s flush)) = fst (RtDeflate14.dispatch flush t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) (snd (RtDeflate14.dispatch flush t)) pre_out pre_in
  /\ mt0_inv_g w m (snd (RtDeflate14.dispatch flush t))
  /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.run_compress_func s flush))
  /\ (fst (RtDeflate14.dispatch flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.Deflate.run_compress_func s flush)) = 0).
Proof.
  intros w m s t pre_out pre_in flush Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof ((m0g_level _ _) _ H0) as L0.
  unfold ubsan_halts.Z.Deflate.run_compress_func, RtDeflate14.dispatch. rewrite Hlev, L0. change (Z.eqb 0 0) with true.
    cbv iota.
  pose proof ((sti_entry0_g w m) s t pre_out pre_in Hrel H0 He Hp) as Si.
  destruct ((st_deflate_stored_l0g_w w m) s t pre_out pre_in flush Si ((mt0_rp_g w m) t H0) He)
    as (A & B & C & D & E & F & G & K).
  split; [exact A|]. split; [exact B|]. split; [exact ((mt0_of_g w m) t _ H0 D E F)|]. split; [exact G | exact K].
Qed.
(* Corollary of the general lemma above. *)
Theorem br_dispatch0g : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s flush)) = fst (RtDeflate14.dispatch flush t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) (snd (RtDeflate14.dispatch flush t)) pre_out pre_in
  /\ mt0_inv (snd (RtDeflate14.dispatch flush t))
  /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.run_compress_func s flush))
  /\ (fst (RtDeflate14.dispatch flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.Deflate.run_compress_func s flush)) = 0).
Proof.
  intros s t pre_out pre_in flush Hrel Hm Hc Hp.
  pose proof (rt_bi_cfg_k t (or_intror (or_introl Hm))) as Cf.
  destruct (br_dispatch0g_g 15 8 s t pre_out pre_in flush Hrel (mt0_inv_to_g t Hm) (em_core_b0_to_w s Hc) Hp)
    as (E1 & D & M & C & F).
  pose proof (RtDeflate14Facts.cf_dispatch flush t) as Ecf.
  split; [exact E1|]. split; [exact D|].
  split; [apply (mt0_inv_of_g_cfg _ M); rewrite Ecf; exact (cfg_wrap_ne0 _ Cf)|].
  split; [|exact F].
  exact (em_core_b0_of_w _ (dst_rel_lbs _ _ _ _ D ltac:(rewrite Ecf; exact Cf)) C).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The block driver at level 0, Z_BLOCK                                  *)
(* ------------------------------------------------------------------------- *)

Theorem br_blocks_l0b_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  exists code t', RtDeflate14.deflate_run Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s Z_BLOCK) = code
    /\ dst_rel (fst (s5_tail s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (s5_tail s Z_BLOCK)).
Proof.
  intros w m s t pre_out pre_in Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
  pose proof (dst_rel_la _ _ _ _ Hrel) as Hla.
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  rewrite <- Hai, Hla, <- Hstat.
  change (Z.eqb Z_BLOCK Z_NO_FLUSH) with false. change (Z.eqb Z_BLOCK Base.Z_NO_FLUSH) with false.
  change (ubsan_halts.Z.DeflateState.ds_status s =? RtDeflate14.FINISH_STATE) with (ubsan_halts.Z.DeflateState.ds_status
    s =? ubsan_halts.Z.DeflateState.FINISH_STATE).
  cbn [negb andb].
  destruct (negb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) =? 0) || negb (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) =? 0)
            || negb (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.FINISH_STATE)) eqn:Ec.
  2:{ cbv beta iota.
      change (negb (Z.eqb Z_BLOCK Z_FINISH)) with true. change (negb (Z.eqb Z_BLOCK Base.Z_FINISH)) with true.
      cbv iota. exists Z_OK, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
      split; [left; exact H0 | exact He]. }
  cbv beta iota.
  pose proof ((br_dispatch0g_g w m) s t pre_out pre_in Z_BLOCK Hrel H0 He Hp) as (Hbs & Hrel1 & Hmt1 & Hb1 & _).
  destruct (ubsan_halts.Z.Deflate.run_compress_func s Z_BLOCK) as [s1 bst] eqn:Er.
  destruct (RtDeflate14.dispatch Z_BLOCK t) as [bs sa] eqn:Ed.
  cbn [fst snd] in Hbs, Hrel1, Hmt1, Hb1.
  destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
  destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs.
  - (* need_more *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    rewrite Ha1.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt0_set_lastflush_g w m) sa (-1) Hmt1) | exact (e0_set_last_flush_g s1 (-1) Hb1)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel1|]. split; [left; exact Hmt1 | exact Hb1].
  - (* block_done: no marker at Z_BLOCK; the flush, then Z_OK *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    change (Z.eqb Z_BLOCK Z_PARTIAL_FLUSH) with false. change (Z.eqb Z_BLOCK RtDeflate14.Z_PARTIAL_FLUSH) with false.
    change (negb (Z.eqb Z_BLOCK Z_BLOCK)) with false. change (negb (Z.eqb Z_BLOCK Base.Z_BLOCK)) with false.
    cbv iota.
    destruct (em_core_b0_facts_g s1 Hb1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s1 sa pre_out pre_in Hrel1 F1 F2 F3 F4 F5 F6 F7) as Hrel3.
    pose proof (em_core_b0_fp_g s1 Hb1) as Hb3.
    pose proof ((mt0_fp_g w m) sa Hmt1) as Hmt3.
    destruct (dst_rel_avail _ _ _ _ Hrel3) as [Ha3 _].
    rewrite Ha3.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s1))) 0) eqn:Ez3.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel3)|].
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt3) | exact (e0_set_last_flush_g _ (-1) Hb3)].
    + change (negb (Z.eqb Z_BLOCK Z_FINISH)) with true. change (negb (Z.eqb Z_BLOCK Base.Z_FINISH)) with true.
      cbv iota.
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel3|]. split; [left; exact Hmt3 | exact Hb3].
  - (* finish_started (deflate_stored does not return it; handled as written) *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    pose proof (dst_rel_set_status s1 sa pre_out pre_in ubsan_halts.Z.DeflateState.FINISH_STATE RtDeflate14.FINISH_STATE
      eq_refl Hrel1) as Hrel2.
    pose proof ((mt0_set_status_g w m) sa RtDeflate14.FINISH_STATE Hmt1) as Hmt2.
    pose proof (e0_set_status_g s1 ubsan_halts.Z.DeflateState.FINISH_STATE Hb1) as Hb2.
    assert (Ea : RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.setD_status RtDeflate14.FINISH_STATE sa))
                 = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
                   (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) by exact Ha1.
    rewrite Ea.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel2)|].
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact (e0_set_last_flush_g _ (-1) Hb2)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact Hmt2 | exact Hb2].
  - (* finish_done (likewise): FINISH_STATE, and Z_OK below Z_FINISH *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    pose proof (dst_rel_set_status s1 sa pre_out pre_in ubsan_halts.Z.DeflateState.FINISH_STATE RtDeflate14.FINISH_STATE
      eq_refl Hrel1) as Hrel2.
    pose proof ((mt0_set_status_g w m) sa RtDeflate14.FINISH_STATE Hmt1) as Hmt2.
    pose proof (e0_set_status_g s1 ubsan_halts.Z.DeflateState.FINISH_STATE Hb1) as Hb2.
    change (negb (Z.eqb Z_BLOCK Z_FINISH)) with true. change (negb (Z.eqb Z_BLOCK Base.Z_FINISH)) with true.
    cbv iota.
    eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
    split; [exact Hrel2|]. split; [left; exact Hmt2 | exact Hb2].
Qed.
(* Corollary of the general lemma above. *)
Theorem br_blocks_l0b : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  exists code t', RtDeflate14.deflate_run Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s Z_BLOCK) = code
    /\ dst_rel (fst (s5_tail s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (s5_tail s Z_BLOCK)).
Proof.
  intros s t pre_out pre_in Hrel Hm Hc Hp.
  pose proof (rt_bi_cfg_k t (or_intror (or_introl Hm))) as Cf.
  destruct (br_blocks_l0b_g 15 8 s t pre_out pre_in Hrel (mt0_inv_to_g t Hm) (em_core_b0_to_w s Hc) Hp)
    as (code & t' & E & Ec & D & M & C).
  pose proof (RtDeflate14Facts.cf_run _ _ _ _ E) as Ecf.
  exists code, t'. split; [exact E|]. split; [exact Ec|]. split; [exact D|].
  split; [apply (mt0_fin0_of_g_cfg t' M); rewrite Ecf; exact (cfg_wrap_ne0 _ Cf)|].
  exact (em_core_b0_of_w _ (dst_rel_lbs _ _ _ _ D ltac:(rewrite Ecf; exact Cf)) C).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The body and the call at level 0, Z_BLOCK                             *)
(* ------------------------------------------------------------------------- *)

Lemma m4b_body_l0b_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  exists code t', RtDeflate14.deflate_body Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s Z_BLOCK) = code
    /\ dst_rel (fst (s5_body s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (s5_body s Z_BLOCK)).
Proof.
  intros w m s t pre_out pre_in Hrel H0 He Hp Hst.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof ((mtg_wrap _ _) _ ((m0g_idle _ _) _ H0)) as Hw1. change (0 <= RtDeflate14.d_wrap t <= 2) in Hw1.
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
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg_g _ _ He)]. }
  cbv beta iota zeta.
  try rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  4:{ (* GZIP_STATE (statement r3, wrap 2; gzhead = Z_NULL): the gzip header, then the block driver *)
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
    pose proof (pair_gzip_header_l0_g s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt0_inv_frame_g w m) t (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) F1 F2 F3 F4 F5 F6
      (rt_gzhdr_matches t) (eq_trans (flush_pending_symnext _) eq_refl) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      exact ((br_blocks_l0b_g w m) s2 _ pre_out pre_in Hrel2 Hmt2 Hb2 Enz). }
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with true.
      cbv beta iota zeta.
    destruct (Z.eqb_spec (RtDeflate14.d_wrap t) 0) as [Wz|Wz]; cbn [andb]; cbv beta iota zeta.
    * (* B3, raw (wrap 0): BUSY_STATE with no header, then the block driver *)
      assert (Hrel' : dst_rel (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)
        (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t) pre_out pre_in)
        by exact (dst_rel_set_status s t pre_out pre_in ubsan_halts.Z.DeflateState.BUSY_STATE RtDeflate14.BUSY_STATE
          eq_refl Hrel).
      assert (Hmt' : mt0_inv_g w m (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t)) by exact ((mt0_set_status_g w m)
        t RtDeflate14.BUSY_STATE H0).
      assert (He' : em_core_b0_w (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)) by
        exact (e0_set_status_g s ubsan_halts.Z.DeflateState.BUSY_STATE He).
      change (ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateState.set_status s
        ubsan_halts.Z.DeflateState.BUSY_STATE)) with ubsan_halts.Z.DeflateState.BUSY_STATE.
      change (RtDeflate14.d_status (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t)) with RtDeflate14.BUSY_STATE.
      change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false. change
        (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false.
      change (Z.eqb RtDeflate14.BUSY_STATE RtDeflate14.INIT_STATE) with false. change (Z.eqb RtDeflate14.BUSY_STATE
        RtDeflate14.GZIP_STATE) with false.
      cbv beta iota zeta.
      exact ((br_blocks_l0b_g w m) _ _ pre_out pre_in Hrel' Hmt' He' Hp).
    * (* zlib (wrap 1): the header *)
    try rewrite <- Hstat. rewrite ?Ei. try change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_l0_g s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt0_inv_frame_g w m) t (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) F1 F2 F3 F4 F5 F6
      (rt_hdr_matches t) (eq_trans (flush_pending_symnext _) (zlib_header_symnext t)) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
        false. cbv beta iota.
      exact ((br_blocks_l0b_g w m) s2 _ pre_out pre_in Hrel2 Hmt2 Hb2 Enz).
  -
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
    exact ((br_blocks_l0b_g w m) s t pre_out pre_in Hrel H0 He Hp).
  -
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
    exact ((br_blocks_l0b_g w m) s t pre_out pre_in Hrel H0 He Hp).
Qed.
(* Corollary of the general lemma above. *)
Lemma m4b_body_l0b : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  exists code t', RtDeflate14.deflate_body Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s Z_BLOCK) = code
    /\ dst_rel (fst (s5_body s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (s5_body s Z_BLOCK)).
Proof.
  intros s t pre_out pre_in Hrel Hm Hc Hp Hst.
  pose proof (rt_bi_cfg_k t (or_intror (or_introl Hm))) as Cf.
  destruct (m4b_body_l0b_g 15 8 s t pre_out pre_in Hrel (mt0_inv_to_g t Hm) (em_core_b0_to_w s Hc) Hp Hst)
    as (code & t' & E & Ec & D & M & C).
  pose proof (RtDeflate14Facts.cf_body _ _ _ _ E) as Ecf.
  exists code, t'. split; [exact E|]. split; [exact Ec|]. split; [exact D|].
  split; [apply (mt0_fin0_of_g_cfg t' M); rewrite Ecf; exact (cfg_wrap_ne0 _ Cf)|].
  exact (em_core_b0_of_w _ (dst_rel_lbs _ _ _ _ D ltac:(rewrite Ecf; exact Cf)) C).
Qed.

Theorem m4b_call_mt0b_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
Proof.
  intros w m s t pre_out pre_in Hrel H0 Hb Hst Hao.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false).
  { unfold ubsan_halts.Z.Deflate.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq_g s Z_BLOCK Hck ltac:(cbv [Z_BLOCK]; lia) ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK Z_BLOCK = false) by reflexivity.
  assert (E3 : Z.ltb Z_BLOCK 0 = false) by reflexivity.
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb
    Z_BLOCK Z_FINISH)) eqn:Efin.
  { exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg_g _ _ Hb)]. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in Z_BLOCK Z_BLOCK eq_refl Hrel) as Hrel0.
  pose proof ((mt0_set_lastflush_g w m) t Z_BLOCK H0) as Hmt0.
  pose proof (e0_set_last_flush_g s Z_BLOCK Hb) as Hb0.
  set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s Z_BLOCK) in *. set (t0 := RtDeflate14.setD_lastflush Z_BLOCK t)
    in *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
  - destruct (em_core_b0_facts_g s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b0_fp_g s0 Hb0) as Hb1.
    pose proof ((mt0_fp_g w m) t0 Hmt0) as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt1) | exact (e0_set_last_flush_g _ (-1) Hb1)].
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
                       ubsan_halts.Z.DeflateState.FINISH_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite Est1; exact Hst).
      exact ((m4b_body_l0b_g w m) _ _ pre_out pre_in Hrel1 Hmt1 Hb1 Hp1 Hst1).
  - apply negb_false_iff, Z.eqb_eq in Ep.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RtDeflate14.RANK with ubsan_halts.Z.Deflate.RANK.
    destruct ((ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0) =? 0) &&
      (ubsan_halts.Z.Deflate.RANK Z_BLOCK <=? ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
              && negb (Z_BLOCK =? Z_FINISH)) eqn:Er.
    + exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (e0_msg_g _ _ Hb0)].
    + assert (Est0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.ds_status s) by (unfold s0;
      autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.INIT_STATE \/
        ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE \/
                       ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.GZIP_STATE)
        by (rewrite Est0; exact Hst).
      exact ((m4b_body_l0b_g w m) _ _ pre_out pre_in Hrel0 Hmt0 Hb0 Ep Hst0).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_mt0b : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
Proof.
  intros s t pre_out pre_in Hrel Hm Hc Hst Hao.
  pose proof (rt_bi_cfg_k t (or_intror (or_introl Hm))) as Cf.
  destruct (m4b_call_mt0b_g 15 8 s t pre_out pre_in Hrel (mt0_inv_to_g t Hm) (em_core_b0_to_w s Hc) Hst Hao)
    as (code & t' & E & Ec & D & M & C).
  pose proof (cfg_deflate _ _ _ _ E) as Ecf.
  exists code, t'. split; [exact E|]. split; [exact Ec|]. split; [exact D|].
  split; [apply (mt0_fin0_of_g_cfg t' M); rewrite Ecf; exact (cfg_wrap_ne0 _ Cf)|].
  exact (em_core_b0_of_w _ (dst_rel_lbs _ _ _ _ D ltac:(rewrite Ecf; exact Cf)) C).
Qed.

(** From the after-trailer state a Z_BLOCK call is Z_STREAM_ERROR on both sides (FINISH_STATE, flush <> Z_FINISH). *)
(** From the after-trailer state a Z_BLOCK call is Z_STREAM_ERROR on both sides (FINISH_STATE, flush <> Z_FINISH). *)
Theorem m4b_call_fin0b_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin0_inv_g w m t -> em_core_b0_w s -> 0 < ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
Proof.
  intros w m s t pre_out pre_in Hrel Hfin Hb Hao.
  pose proof Hfin as (Fw & Fst & Fla & Fmt).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
    exact Fst).
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false) by (unfold ubsan_halts.Z.Deflate.deflateStateCheck;
    rewrite Hs0; reflexivity).
  rewrite (s5_core_eq_g s Z_BLOCK Hck ltac:(cbv [Z_BLOCK]; lia) ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK Z_BLOCK = false) by reflexivity.
  assert (E3 : Z.ltb Z_BLOCK 0 = false) by reflexivity.
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  rewrite Hs0. change (ubsan_halts.Z.DeflateState.FINISH_STATE =? ubsan_halts.Z.DeflateState.FINISH_STATE) with true.
  change (Z_BLOCK =? Z_FINISH) with false. cbn [andb negb]. cbv iota.
  exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (e0_msg_g _ _ Hb)].
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_fin0b : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin0_inv t -> em_core_b0 s -> 0 < ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
Proof.
  intros s t pre_out pre_in Hrel Hf Hc Hao.
  pose proof (rt_bi_cfg_k t (or_intror (or_intror Hf))) as Cf.
  assert (Hfg : fin0_inv_g 15 8 t)
    by (destruct Hf as (W & S & L & M0); split; [unfold fin_wrap; lia|]; split; [exact S|]; split; [exact L|];
        exact (mt0_inv_to_g _ M0)).
  destruct (m4b_call_fin0b_g 15 8 s t pre_out pre_in Hrel Hfg (em_core_b0_to_w s Hc) Hao)
    as (code & t' & E & Ec & D & M & C).
  pose proof (cfg_deflate _ _ _ _ E) as Ecf.
  exists code, t'. split; [exact E|]. split; [exact Ec|]. split; [exact D|].
  split; [apply (mt0_fin0_of_g_cfg t' M); rewrite Ecf; exact (cfg_wrap_ne0 _ Cf)|].
  exact (em_core_b0_of_w _ (dst_rel_lbs _ _ _ _ D ltac:(rewrite Ecf; exact Cf)) C).
Qed.
