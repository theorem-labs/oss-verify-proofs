(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallT — J2-M4 (b): deflate()'s top function between calls, levels 1-9 (            ,           ; WIP)

    [m4b_call_l19] is [IRelCall.M4b_call] with the step premise [1 <= level] (           levels 1-9 first; level 0
    at Z_NO_FLUSH stays in M4) and [mt_inv t' \/ fin_inv t'] in place of [mt_inv t'] (the trailer).  S5's [deflate_core] is unfolded once over an abstract state ([s5_core_eq]) into the
    shape of RT's [deflate]: the two guards, [last_flush := flush], the entry drain or the RANK / Z_BUF_ERROR arm, then
    the body ([s5_body] against RT's [deflate_body]: the zlib header at INIT_STATE, IRelCallH; the block driver,
    IRelCallD.br_blocks_g, whose trailer arms end in the PROPOSED [fin_inv], IRelCallF).  Section 5: a call from the
    after-trailer state ([m4b_call_fin]) and the r2 form [m4b_call_r2_l19] (statement issue (3); IRelCallR2). *)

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
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallB Core.Bridge.IRelCallF Core.Bridge.IRelCallD Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader
  Core.Bridge.DEmit.BrDeflate Core.Bridge.DEmit.BrDeflateGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  S5's deflate(), unfolded once                                         *)
(* ------------------------------------------------------------------------- *)

(** What [deflate_core] runs after the entry (Z/Deflate.v:355-371, verbatim but for the names). *)
Definition s5_body (s : ubsan_halts.Z.DeflateState.deflate_state) (flush : Z) : ubsan_halts.Z.DeflateState.deflate_state
  * Z :=
  if Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) 0)
  then ubsan_halts.Z.Deflate.err_return s Z_BUF_ERROR
  else
  let s := if Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.INIT_STATE && Z.eqb
    (ubsan_halts.Z.DeflateState.ds_wrap s) 0 then ubsan_halts.Z.DeflateState.set_status s
    ubsan_halts.Z.DeflateState.BUSY_STATE else s in
  let '(s, r) := if Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.INIT_STATE then
    ubsan_halts.Z.Deflate.deflate_zlib_header s else (s, None) in
  match r with Some rc => (s, rc) | None =>
  let '(s, r) := if Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.GZIP_STATE then
    ubsan_halts.Z.Deflate.deflate_gzip_header s else (s, None) in
  match r with Some rc => (s, rc) | None =>
  s5_tail s flush
  end end.

Lemma s5_core_eq : forall s flush,
  ubsan_halts.Z.Deflate.deflateStateCheck s = false -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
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
  assert (E2 : Z.ltb Z_BLOCK flush = false) by (destruct Hf as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hf as [-> | ->]; reflexivity).
  unfold ubsan_halts.Z.Deflate.deflate_core. rewrite Hc, E1, E2, E3. cbn [orb].
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)); [reflexivity|].
  cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

(** [err_return] writes only [msg], which neither the relation nor em_core reads. *)
Lemma dst_rel_msg : forall s t pre_out pre_in m, dst_rel s t pre_out pre_in ->
  dst_rel (ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_msg
    (ubsan_halts.Z.DeflateState.ds_strm s) m)) t pre_out pre_in.
Proof.
  intros s t pre_out pre_in m H. rel_unfold. unfold ubsan_halts.Z.DeflateState.cs_output in *. autorewrite with s5f_strm
    s5c_msg. rel_close.
Qed.

Lemma em_core_b_msg_g : forall u m, em_core_b_w u -> em_core_b_w (ubsan_halts.Z.DeflateState.set_strm u
  (ubsan_halts.Z.DeflateState.cset_msg (ubsan_halts.Z.DeflateState.ds_strm u) m)).
Proof.
  intros u m [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_msg : forall u m, em_core_b u -> em_core_b (ubsan_halts.Z.DeflateState.set_strm u
  (ubsan_halts.Z.DeflateState.cset_msg (ubsan_halts.Z.DeflateState.ds_strm u) m)).
Proof.
  intros u m B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_msg_g u m (em_core_b_to_w u B)).
Qed.

Lemma rt_hdr_status : forall t, RtDeflate14.d_status (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) =
  ubsan_halts.Z.DeflateState.BUSY_STATE.
Proof.
  intros t. destruct (rt_flush_pending_frame (RtDeflate14.zlib_header t)) as (_ & F2 & _). rewrite F2. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The body                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma m4b_body_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate_body flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt_inv_g gw gm t' \/ fin_inv_g gw gm t') /\ em_core_b_w (fst (s5_body s flush)).
Proof.
  intros gw gm EP s t pre_out pre_in flush Hfl Hrel Hmt He Hst Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof ((mtg_wrap _ _) _ Hmt) as Hw1.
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
      assert (Hmt' : mt_inv_g gw gm (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t))
        by exact ((mt_inv_set_status_g gw gm) t RtDeflate14.BUSY_STATE Hmt).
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
      exact ((br_blocks_g_g gw gm EP) _ _ pre_out pre_in flush Hfl Hrel' Hmt' He' Hl1).
    * (* zlib (wrap 1): the header *)
    try rewrite <- Hstat. rewrite ?Ei. try change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_g_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt_inv_g_frame gw gm) t (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) F1 F2 F3 F4 F5 F6
                  (eq_trans (flush_pending_symnext _) (zlib_header_symnext t)) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + (* the header bytes did not all fit: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt_inv_set_lastflush_g gw gm) _ (-1) Hmt2) | exact Hb2].
    + (* the header is out: BUSY_STATE, the block driver *)
      change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained_g _ Hb2 Enz) as He2.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
        false. cbv beta iota.
      exact ((br_blocks_g_g gw gm EP) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 He2 ltac:(rewrite F1; exact Hl1)).
  - (* BUSY_STATE: the block driver *)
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
    exact ((br_blocks_g_g gw gm EP) s t pre_out pre_in flush Hfl Hrel Hmt He Hl1).
  - (* FINISH_STATE (no input left): the block driver *)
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
    exact ((br_blocks_g_g gw gm EP) s t pre_out pre_in flush Hfl Hrel Hmt He Hl1).
  - (* GZIP_STATE (statement r3, wrap 2; the gzhead = Z_NULL arm, the only one either model has): the gzip header,
       then the block driver if it all went out *)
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
    pose proof ((mt_inv_g_frame gw gm) t (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) F1 F2 F3 F4 F5 F6
                  (eq_trans (flush_pending_symnext _) eq_refl) Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + (* the header bytes did not all fit: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt_inv_set_lastflush_g gw gm) _ (-1) Hmt2) | exact Hb2].
    + (* the header is out: the block driver *)
      change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained_g _ Hb2 Enz) as He2.
      exact ((br_blocks_g_g gw gm EP) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 He2 ltac:(rewrite F1; exact Hl1)).
Qed.
(* Corollary of the general lemma above. *)
Lemma m4b_body : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate_body flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_body s flush)).
Proof.
  intros s t pre_out pre_in flush Hf Hd Hm He Hst Hl.
  destruct (k3_cfg_of_mt t Hm) as (C & W).
  destruct (m4b_body_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hf Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hst Hl) as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_body _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The call                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_l19_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_core_b_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv_g gw gm t' \/ fin_inv_g gw gm t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros gw gm EP s t pre_out pre_in flush Hfl Hrel Hmt Hb Hst Hao _ Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false).
  { unfold ubsan_halts.Z.Deflate.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq s flush Hck Hfl ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (destruct Hfl as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hfl as [-> | ->]; reflexivity).
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)) eqn:Efin.
  { (* FINISH_STATE and not Z_FINISH: Z_STREAM_ERROR *)
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg_g _ _ Hb)]. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof ((mt_inv_set_lastflush_g gw gm) t flush Hmt) as Hmt0.
  pose proof (em_core_b_set_last_flush_g s flush Hb) as Hb0.
  set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s flush) in *. set (t0 := RtDeflate14.setD_lastflush flush t) in
    *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
  - (* the queue holds bytes from the last call: drain it *)
    destruct (em_core_b_facts_g s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b_fp_g s0 Hb0) as Hb1.
    destruct (rt_flush_pending_frame t0) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    pose proof ((mt_inv_g_frame gw gm) t0 (RtDeflate14.flush_pending t0) R1 R4 R5 R6 R7 R8 (flush_pending_symnext t0)
      Hmt0)
      as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
    + (* the room is full again: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt_inv_set_lastflush_g gw gm) _ (-1) Hmt1) | exact (em_core_b_set_last_flush_g _ (-1) Hb1)].
    + (* the queue is empty now: the body *)
      destruct F2 as (G1 & _ & G3 & _).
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
      assert (Hl1' : 1 <= Chunk.dg_level (RtDeflate14.d_cfg (RtDeflate14.flush_pending t0))) by (rewrite R1; exact Hl1).
      exact ((m4b_body_g gw gm EP) _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 (em_inv_of_b_drained_g _ Hb1 Hp1) Hst1 Hl1').
  - (* the queue is empty *)
    apply negb_false_iff, Z.eqb_eq in Ep.
    pose proof (em_inv_of_b_drained_g _ Hb0 Ep) as He0.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RtDeflate14.RANK with ubsan_halts.Z.Deflate.RANK.
    destruct ((ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0) =? 0) &&
      (ubsan_halts.Z.Deflate.RANK flush <=? ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + (* no new input and no stronger flush: Z_BUF_ERROR *)
      exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (em_core_b_msg_g _ _ Hb0)].
    + assert (Est0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.ds_status s) by (unfold s0;
      autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.INIT_STATE \/
        ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE \/
                       ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite
                       Est0; exact Hst).
      exact ((m4b_body_g gw gm EP) _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 He0 Hst0 Hl1).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_l19 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv t -> em_core_b s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hf Hd Hm Hb Hst Ha Hr Hl.
  destruct (k3_cfg_of_mt t Hm) as (C & W).
  destruct (m4b_call_l19_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hf Hd (mt_inv_to_g t Hm)
              (em_core_b_to_w s Hb) Hst Ha Hr Hl) as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_deflate _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  After the trailer (PROPOSED r2, fin_inv): a further call only drains   *)
(* ------------------------------------------------------------------------- *)

Lemma fin_inv_set_lastflush_g : forall gw gm t v, fin_inv_g gw gm t -> fin_inv_g gw gm (RtDeflate14.setD_lastflush v t).
Proof.
  intros gw gm t v (W & S & L & M). split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact ((mt_inv_g_frame gw gm) (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t) (RtDeflate14.setD_wrap (-
    RtDeflate14.d_wrap t) (RtDeflate14.setD_lastflush v t))
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl M).
Qed.
(* Corollary of the general lemma above. *)
Lemma fin_inv_set_lastflush : forall t v, fin_inv t -> fin_inv (RtDeflate14.setD_lastflush v t).
Proof.
  intros t v (Hw & Hs & Hl & Hm).
  assert (G : fin_inv_g 15 8 t).
  { split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|]. exact (mt_inv_to_g _ Hm). }
  destruct (fin_inv_set_lastflush_g 15 8 t v G) as (_ & S & L & M).
  assert (W : RtDeflate14.d_wrap (RtDeflate14.setD_lastflush v t) = RtDeflate14.d_wrap t) by reflexivity.
  split; [rewrite W; lia|]. split; [exact S|]. split; [exact L|].
  apply (proj2 (mt_inv_g_15_8 _)). split; [exact M|]. cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. rewrite W. lia.
Qed.

Lemma fin_inv_fp_g : forall gw gm t, fin_inv_g gw gm t -> fin_inv_g gw gm (RtDeflate14.flush_pending t).
Proof.
  intros gw gm t (W & S & L & M).
  destruct (rt_flush_pending_frame t) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
  split; [rewrite R4; exact W|]. split; [rewrite R2; exact S|]. split; [rewrite R5; exact L|].
  rewrite R4.
  exact ((mt_inv_g_frame gw gm) (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t) (RtDeflate14.setD_wrap (-
    RtDeflate14.d_wrap t) (RtDeflate14.flush_pending t))
           R1 eq_refl R5 R6 R7 R8 (flush_pending_symnext t) M).
Qed.
(* Corollary of the general lemma above. *)
Lemma fin_inv_fp : forall t, fin_inv t -> fin_inv (RtDeflate14.flush_pending t).
Proof.
  intros t (Hw & Hs & Hl & Hm).
  assert (G : fin_inv_g 15 8 t).
  { split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|]. exact (mt_inv_to_g _ Hm). }
  destruct (fin_inv_fp_g 15 8 t G) as (_ & S & L & M).
  assert (W : RtDeflate14.d_wrap (RtDeflate14.flush_pending t) = RtDeflate14.d_wrap t)
    by (unfold RtDeflate14.flush_pending; cbv zeta; destruct (Z.eqb _ 0); reflexivity).
  split; [rewrite W; lia|]. split; [exact S|]. split; [exact L|].
  apply (proj2 (mt_inv_g_15_8 _)). split; [exact M|]. cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. rewrite W. lia.
Qed.

(** At FINISH_STATE with wrap -1 and no lookahead, both bodies return Z_STREAM_END (or Z_BUF_ERROR on new input). *)
(** At FINISH_STATE with wrap -1 and no lookahead, both bodies return Z_STREAM_END (or Z_BUF_ERROR on new input). *)
Lemma m4b_body_fin_g : forall gw gm s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin_inv_g gw gm t -> em_inv_w s ->
  exists code t', RtDeflate14.deflate_body Z_FINISH t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s Z_FINISH) = code
    /\ dst_rel (fst (s5_body s Z_FINISH)) t' pre_out pre_in
    /\ (mt_inv_g gw gm t' \/ fin_inv_g gw gm t') /\ em_core_b_w (fst (s5_body s Z_FINISH)).
Proof.
  intros gw gm s t pre_out pre_in Hrel Hfin He.
  pose proof Hfin as (Fw & Fst & Fla & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  assert (Hla : ubsan_halts.Z.DeflateState.ds_lookahead s = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)).
  { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
    destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
  assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
    exact Fst).
  (* fin_wrap admits wrap 0 (a raw finish): the INIT-and-raw reset test is decided by the status alone at
     FINISH_STATE, and [wrap <= 0] holds in all three cases, so the raw case runs the same path. *)
  assert (W3 : (ubsan_halts.Z.DeflateState.ds_wrap s <=? 0) = true) by (rewrite Hwrap; destruct Fw as [E|[E|E]]; rewrite
    E; reflexivity).
  assert (W4 : (RtDeflate14.d_wrap t <=? 0) = true) by (destruct Fw as [E|[E|E]]; rewrite E; reflexivity).
  assert (Hl0 : ubsan_halts.Z.DeflateState.ds_lookahead s = 0) by (rewrite Hla; exact Fla).
  assert (C1 : (ubsan_halts.Z.DeflateState.FINISH_STATE =? ubsan_halts.Z.DeflateState.FINISH_STATE) = true) by
    reflexivity.
  assert (C2 : (RtDeflate14.FINISH_STATE =? RtDeflate14.FINISH_STATE) = true) by reflexivity.
  assert (C3 : (ubsan_halts.Z.DeflateState.FINISH_STATE =? ubsan_halts.Z.DeflateState.INIT_STATE) = false) by
    reflexivity.
  assert (C4 : (RtDeflate14.FINISH_STATE =? RtDeflate14.INIT_STATE) = false) by reflexivity.
  assert (C5 : (ubsan_halts.Z.DeflateState.FINISH_STATE =? ubsan_halts.Z.DeflateState.GZIP_STATE) = false) by
    reflexivity.
  assert (C6 : (RtDeflate14.FINISH_STATE =? RtDeflate14.GZIP_STATE) = false) by reflexivity.
  assert (C7 : (-1 =? 0) = false) by reflexivity.
  assert (C8 : (0 =? 0) = true) by reflexivity.
  assert (C9 : (Z_FINISH =? Z_NO_FLUSH) = false) by reflexivity.
  assert (C10 : (Z_FINISH =? Base.Z_NO_FLUSH) = false) by reflexivity.
  assert (C11 : (Z_FINISH =? Z_FINISH) = true) by reflexivity.
  assert (C12 : (-1 <=? 0) = true) by reflexivity.
  assert (C13 : (Z_FINISH =? Base.Z_FINISH) = true) by reflexivity.
  unfold s5_body, RtDeflate14.deflate_body. rewrite Hai.
  destruct (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) eqn:Ein.
  2:{ (* new input at FINISH_STATE: Z_BUF_ERROR *)
    rewrite Hs0, Fst, C1, C2. cbn [andb negb]. cbv iota.
    exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|].
    split; [right; exact Hfin | exact (em_core_b_msg_g _ _ (em_core_b_of_g s He))]. }
  do 5 (rewrite ?Hs0, ?Fst, ?W3, ?W4, ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; cbn [andb orb negb]; cbv beta iota zeta).
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  do 5 (rewrite ?Hai, ?Ein, ?Hl0, ?Fla, ?Hs0, ?Fst, ?W3, ?W4, ?C1, ?C2, ?C8, ?C9, ?C10, ?C11, ?C12, ?C13;
        cbn [andb orb negb]; cbv beta iota zeta).
  exists Z_STREAM_END, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
  split; [right; exact Hfin | exact (em_core_b_of_g s He)].
Qed.
(* Corollary of the general lemma above. *)
Lemma m4b_body_fin : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin_inv t -> em_inv s ->
  exists code t', RtDeflate14.deflate_body Z_FINISH t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s Z_FINISH) = code
    /\ dst_rel (fst (s5_body s Z_FINISH)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_body s Z_FINISH)).
Proof.
  intros s t pre_out pre_in Hd Hfi He.
  destruct (k3_cfg_of_fin t Hfi) as (C & W).
  destruct (m4b_body_fin_g 15 8 s t pre_out pre_in Hd (k3_fin_to_g t Hfi) (em_inv_w_of s He))
    as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_body _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.

Theorem m4b_call_fin_g : forall gw gm s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> fin_inv_g gw gm t -> em_core_b_w s -> 0 < ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv_g gw gm t' \/ fin_inv_g gw gm t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros gw gm s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao.
  pose proof Hfin as (Fw & Fst & Fla & Fmt).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
    exact Fst).
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false) by (unfold ubsan_halts.Z.Deflate.deflateStateCheck;
    rewrite Hs0; reflexivity).
  rewrite (s5_core_eq s flush Hck Hfl ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (destruct Hfl as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hfl as [-> | ->]; reflexivity).
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  rewrite Hs0. change (ubsan_halts.Z.DeflateState.FINISH_STATE =? ubsan_halts.Z.DeflateState.FINISH_STATE) with true.
  destruct Hfl as [-> | ->].
  - (* Z_NO_FLUSH at FINISH_STATE: Z_STREAM_ERROR *)
    change (Z_NO_FLUSH =? Z_FINISH) with false. cbn [andb negb]. cbv iota.
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (em_core_b_msg_g _ _ Hb)].
  - change (Z_FINISH =? Z_FINISH) with true. cbn [andb negb]. cbv iota zeta.
    pose proof (dst_rel_set_last_flush s t pre_out pre_in Z_FINISH Z_FINISH eq_refl Hrel) as Hrel0.
    pose proof ((fin_inv_set_lastflush_g gw gm) t Z_FINISH Hfin) as Hfin0.
    pose proof (em_core_b_set_last_flush_g s Z_FINISH Hb) as Hb0.
    set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s Z_FINISH) in *. set (t0 := RtDeflate14.setD_lastflush
      Z_FINISH t) in *.
    rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
    destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
    + destruct (em_core_b_facts_g s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
      pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
      pose proof (em_core_b_fp_g s0 Hb0) as Hb1.
      pose proof ((fin_inv_fp_g gw gm) t0 Hfin0) as Hfin1.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
        (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [right; exact ((fin_inv_set_lastflush_g gw gm) _ (-1) Hfin1) | exact (em_core_b_set_last_flush_g _ (-1) Hb1)].
      * destruct F2 as (G1 & _ & G3 & _).
        destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
        assert (Hp1 : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s0) = 0) by exact
          (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
        exact ((m4b_body_fin_g gw gm) _ _ pre_out pre_in Hrel1 Hfin1 (em_inv_of_b_drained_g _ Hb1 Hp1)).
    + apply negb_false_iff, Z.eqb_eq in Ep.
      pose proof (em_inv_of_b_drained_g _ Hb0 Ep) as He0.
      rewrite !andb_false_r. cbv iota.
      exact ((m4b_body_fin_g gw gm) _ _ pre_out pre_in Hrel0 Hfin0 He0).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_fin : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> fin_inv t -> em_core_b s -> 0 < ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hf Hd Hfi Hb Ha.
  destruct (k3_cfg_of_fin t Hfi) as (C & W).
  destruct (m4b_call_fin_g 15 8 s t pre_out pre_in flush Hf Hd (k3_fin_to_g t Hfi) (em_core_b_to_w s Hb) Ha)
    as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_deflate _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.

(** The PROPOSED r2 form of [IRelCall.M4b_call] (statement issue (3)), with the step premise [1 <= level]. *)
(** The PROPOSED r2 form of [IRelCall.M4b_call] (statement issue (3)), with the step premise [1 <= level]. *)
Theorem m4b_call_r2_l19_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> (mt_inv_g gw gm t \/ fin_inv_g gw gm t) -> em_core_b_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv_g gw gm t' \/ fin_inv_g gw gm t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros gw gm EP s t pre_out pre_in flush Hfl Hrel [Hmt|Hfin] Hb Hst Hao Hroom Hl1.
  - exact ((m4b_call_l19_g gw gm EP) s t pre_out pre_in flush Hfl Hrel Hmt Hb Hst Hao Hroom Hl1).
  - exact ((m4b_call_fin_g gw gm) s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_r2_l19 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hf Hd Hmf Hb Hst Ha Hr Hl.
  destruct (k3_cfg_of_mtfin t Hmf) as (C & W).
  destruct (m4b_call_r2_l19_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hf Hd (k3_mtfin_to_g t Hmf)
              (em_core_b_to_w s Hb) Hst Ha Hr Hl) as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_deflate _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.
