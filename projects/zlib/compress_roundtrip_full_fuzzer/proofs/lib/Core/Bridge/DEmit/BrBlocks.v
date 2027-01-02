(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrBlocks — pair D8 of           the block driver at [Z_FINISH], S5 vs RT.

    S5's [deflate_blocks s 4] followed by the tail of [deflate_core] (return an early code, else
    the end-of-stream code or the trailer: [s5_tail]) against RT's [deflate_run 4], which has the
    same tail inside.  Both test the same condition, which holds ([status <> FINISH_STATE]), and
    run the same block function ([BrDispatch.br_dispatch]).  Then, by block state:

    - [need_more] / [finish_started]: both return [Z_OK], setting [last_flush] to -1 when the
      output is full;
    - [block_done]: not taken at [Z_FINISH] (S5's own block-function contract
      [RefDeflSafeI4.BFPOST]);
    - [finish_done]: both return [Z_STREAM_END] when [wrap <= 0], else both write the zlib
      trailer: port-small's [DZHeader.pair_deflate_trailer] at level 0 (D13 leaves no symbols),
      pc-deflate's [DZTrailLive.pair_deflate_trailer_live] at levels 1-9 (live symbols; its
      [wrap = 1] from group M's [mt_inv]); J2-G2 (g-residue): at wrap 2 the gzip trailer,
      [DGzTrailLive.pair_deflate_trailer_live_w] (mt_inv now allows either wrapper).

    S5's side conditions come from S5's own safety proof: the state is [RefDeflSafeI4.ST] (the
    call invariant [DC] with fixed sizes), whose [BFPOST] excludes [block_done] and empties the
    queue at [finish_done]; the trailer's [room], [fp_ok] and bit-buffer premises then follow
    from [DC] ([BrTopDefs.dc_room], [fp_ok_of_DC], [dc_bits]).  After the trailer only the
    stream relation is kept:
    the output and the return code are all the deflate entry (D7) reads. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4
  ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3
  ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface
  Core.Bridge.DEmit.BrDispatch Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader
  Core.Bridge.DEmit.DZTrailLive Core.Bridge.DEmit.DGzTrailLive.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** The tail of S5's [deflate_core] after the header states, verbatim. *)
Definition s5_tail (s : ubsan_halts.Z.DeflateState.deflate_state) (flush : Z) : ubsan_halts.Z.DeflateState.deflate_state
  * Z :=
  let '(s, r) := ubsan_halts.Z.Deflate.deflate_blocks s flush in
  match r with Some rc => (s, rc) | None =>
  if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
  else if Z.leb (ubsan_halts.Z.DeflateState.ds_wrap s) 0 then (s, Z_STREAM_END)
  else ubsan_halts.Z.Deflate.deflate_trailer s
  end.

(** S5's block-function contract, as S5's own top-level proof instantiates it
    ([DeflateTaintTop.deflate_m_facts]). *)
Lemma s5_bfpost : forall c0 s0 s flush,
  ubsan_halts.Z.RefDeflSafeI2.C0OK' c0 -> ubsan_halts.Z.RefDeflSafeI4.ST c0 s0 s ->
  ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_status s <>
    ubsan_halts.Z.DeflateState.FINISH_STATE -> 0 <= flush <= 5 ->
  ubsan_halts.Z.RefDeflSafeI4.BFPOST c0 s flush (ubsan_halts.Z.Deflate.run_compress_func s flush).
Proof.
  intros c0 s0 s flush HC0 HS Hp Hst Hfl.
  exact (proj2 (ubsan_halts.Z.RefDeflSafeI4.bf_call _ _ _ _ ubsan_halts.Z.RefDeflSafeL0.stored_bf_spec
    (ubsan_halts.Z.RefDeflSafeL3.huff_bf_spec ubsan_halts.Z.RefDeflSafeI6.FB_CALL_ok)
                  (ubsan_halts.Z.RefDeflSafeL4.rle_bf_spec ubsan_halts.Z.RefDeflSafeI6.FB_CALL_ok)
                    (ubsan_halts.Z.RefDeflSafeL2.fast_bf_spec ubsan_halts.Z.RefDeflSafeI6.FB_CALL_ok)
                  (ubsan_halts.Z.RefDeflSafeL5.slow_bf_spec ubsan_halts.Z.RefDeflSafeI6.FB_CALL_ok) c0 s0 HC0 s flush HS
                    Hp Hst Hfl)).
Qed.

Theorem br_blocks_finish : forall c0 s0 s t pre_out pre_in,
  ubsan_halts.Z.RefDeflSafeI2.C0OK' c0 -> ubsan_halts.Z.RefDeflSafeI4.ST c0 s0 s ->
    ubsan_halts.Z.DeflateState.cs_total_out c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_status s <>
    ubsan_halts.Z.DeflateState.FINISH_STATE ->
  dst_rel s t pre_out pre_in -> mt_inv t -> blk_pre (Chunk.dg_level (RtDeflate14.d_cfg t)) s ->
  exists code t', RtDeflate14.deflate_run 4 t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s 4) = code /\ strm_rel (fst (s5_tail s 4)) t' pre_out pre_in.
Proof.
  intros c0 s0 s t pre_out pre_in HC0 HS Hroom0 Hp Hst Hrel Hmt Hblk.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
  pose proof (s5_bfpost c0 s0 s 4 HC0 HS Hp Hst ltac:(lia)) as HPOST.
  pose proof (br_dispatch s t pre_out pre_in Hrel Hmt Hblk) as Hd.
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  (* the driver's condition holds on both sides *)
  replace (negb (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) || negb
    (ubsan_halts.Z.DeflateState.ds_lookahead s =? 0)
           || negb (4 =? Z_NO_FLUSH) && negb (ubsan_halts.Z.DeflateState.ds_status s =?
             ubsan_halts.Z.DeflateState.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff; split; [reflexivity|];
        apply negb_true_iff, Z.eqb_neq; exact Hst).
  replace (negb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) =? 0) || negb (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) =? 0)
           || negb (4 =? Base.Z_NO_FLUSH) && negb (RtDeflate14.d_status t =? RtDeflate14.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff; split; [reflexivity|];
        apply negb_true_iff, Z.eqb_neq; rewrite <- Hstat; exact Hst).
  cbv beta iota.
  destruct (ubsan_halts.Z.Deflate.run_compress_func s 4) as [s1 bst] eqn:Er.
  destruct (RtDeflate14.dispatch 4 t) as [bs sa] eqn:Ed.
  rewrite ?Er in Hd, HPOST. rewrite ?Ed in Hd.
  cbn [fst snd] in Hd. destruct Hd as (Hbs & Hrel1 & Hpost).
  unfold ubsan_halts.Z.RefDeflSafeI4.BFPOST in HPOST. cbv zeta in HPOST. cbn [fst snd] in HPOST.
  destruct HPOST as (HDC1 & _ & _ & Hbd & Hfin & Hfd).
  destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha _].
  destruct bst; cbn [bs_of] in Hbs; subst bs; cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb].
  - (* need_more *)
    rewrite Ha. eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1) =? 0);
      apply (strm_rel_congr s1 _ sa _ pre_out pre_in); first [reflexivity | exact (dst_rel_strm _ _ _ _ Hrel1)].
  - (* block_done: not at Z_FINISH *)
    exfalso. destruct (Hbd eq_refl) as (_ & Hnf & _). apply Hnf. reflexivity.
  - (* finish_started *)
    assert (Ea : RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.setD_status RtDeflate14.FINISH_STATE sa))
                 = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
                   (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) by exact Ha.
    rewrite Ea. eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE)) =? 0);
      apply (strm_rel_congr s1 _ sa _ pre_out pre_in); first [reflexivity | exact (dst_rel_strm _ _ _ _ Hrel1)].
  - (* finish_done: the end of the stream, or the trailer *)
    try change (Z.eqb 4 Z_FINISH) with true. try change (Z.eqb 4 Base.Z_FINISH) with true. cbn [negb].
    pose proof (dst_rel_set_status s1 sa pre_out pre_in ubsan_halts.Z.DeflateState.FINISH_STATE RtDeflate14.FINISH_STATE
      eq_refl Hrel1) as Hrel2.
    destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & _ & Hw2 & _).
    rewrite <- Hw2.
    destruct (ubsan_halts.Z.DeflateState.ds_wrap (ubsan_halts.Z.DeflateState.set_status s1
      ubsan_halts.Z.DeflateState.FINISH_STATE) <=? 0).
    + eexists _, _. split; [reflexivity|]. cbn [fst snd].
      split; [reflexivity | exact (dst_rel_strm _ _ _ _ Hrel2)].
    + assert (HDC2 : ubsan_halts.Z.RefDeflSafeI1.DC c0 (ubsan_halts.Z.DeflateState.set_status s1
      ubsan_halts.Z.DeflateState.FINISH_STATE)).
      { refine (proj1 (ubsan_halts.Z.RefDeflSafeI3.DC_set_status c0 s1 ubsan_halts.Z.DeflateState.FINISH_STATE HDC1 _ _
        _)).
        - right; right; right; reflexivity.
        - intros _; reflexivity.
        - intros _; exact (Hfin (or_intror eq_refl)). }
      pose proof (dc_room c0 _ 10 HDC2 (Hfd eq_refl) ltac:(lia)) as Hroom2.
      pose proof (fp_ok_of_DC c0 _ (ubsan_halts.Z.RefDeflSafeI2.c0'_ok _ HC0) HDC2 Hroom0) as Hok2.
      assert (Htr : exists t', RtDeflate14.deflate_trailer (RtDeflate14.setD_status RtDeflate14.FINISH_STATE sa)
                               = RtDeflate14.DfRet (snd (ubsan_halts.Z.Deflate.deflate_trailer
                                 (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) t'
                    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer (ubsan_halts.Z.DeflateState.set_status s1
                      ubsan_halts.Z.DeflateState.FINISH_STATE))) t' pre_out pre_in).
      { unfold blk_post in Hpost. revert Hpost. destruct (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0); intros Hpost.
        - (* level 0: no symbols (D13), port-small's trailer *)
          destruct (DZHeader.pair_deflate_trailer _ _ _ _ Hrel2 Hpost Hroom2 Hok2) as (t' & E & H & _).
          exists t'. split; [exact E | exact H].
        - (* levels 1-9: live symbols; wrap 1 or 2 from mt_inv (J2-G2: the gzip trailer too) *)
          destruct (dc_bits c0 _ HDC2 (Hfd eq_refl)) as [Hbv Hlbs].
          exact (DGzTrailLive.pair_deflate_trailer_live_w _ _ _ _ Hrel2 Hroom2 Hok2
                   ltac:(rewrite Hw2; exact (mt_wrap _ Hpost)) Hbv Hlbs). }
      destruct Htr as (t' & Et' & Hs').
      exists (snd (ubsan_halts.Z.Deflate.deflate_trailer (ubsan_halts.Z.DeflateState.set_status s1
        ubsan_halts.Z.DeflateState.FINISH_STATE))), t'.
      split; [exact Et'|]. split; [reflexivity | exact (dst_rel_strm _ _ _ _ Hs')].
Qed.

