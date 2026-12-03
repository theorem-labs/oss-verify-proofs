(** * J2M2.M2RunF — a whole flush-marker call from M2's open state, fast walk (J2-M2, RT side;             ,
                )

    M2RunS for deflate_fast (levels 1-3): given [FastWalkSpec], a marker call from [m2_open] at a fast-walk
    configuration ends in [m2_open] with the new bytes fed, and never answers Z_STREAM_END
    ([m2_marker_call_fast]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Tail M2CallS M2RunS M2CallF.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem run_marker_fast : FastWalkSpec ->
  forall wbits s fed f c t1,
    m2_open wbits s fed -> mk_flush2 f -> cfg_func (dg_level (d_cfg s)) = DfFast ->
    deflate_run f s = DfRet c t1 -> m2_open wbits t1 fed /\ c = Z_OK.
Proof.
  intros HW wbits s fed f c t1 Ho Hf Hfast Hrun.
  destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
  pose proof Hw as (Hh & Hst & Hwr & _ & _ & _ & _ & _ & _ & Hcfg & _ & Havo & _).
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  assert (Edisp : dispatch f s = deflate_fast f s).
  { unfold dispatch. cbv zeta.
    replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false
      by (symmetry; apply Z.eqb_neq; exact (proj1 (m1_strat_ok_not_hr _ Hstrat))).
    replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false
      by (symmetry; apply Z.eqb_neq; exact (proj2 (m1_strat_ok_not_hr _ Hstrat))).
    rewrite Hfast. reflexivity. }
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb (d_status s) FINISH_STATE)) with true in Hrun
    by (rewrite Hst; replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0);
        reflexivity).
  rewrite orb_true_r in Hrun.
  rewrite Edisp in Hrun. unfold deflate_fast in Hrun.
  destruct (HW wbits s fed hdr its slid Ins toks f Hw Hfast Hf0)
    as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
  rewrite Eloop in Hrun.
  destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)].
  - cbv beta iota in Hrun.
    destruct (tail_open_fast wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hw'
                ltac:(rewrite Ecfg'; exact Hfast) Hla' Hss' Hf4)
      as (evs2 & bs & s'' & Etail & Hbs & Hw'' & Hla'' & Hma'' & Hml'' & Hbs'').
    rewrite Etail in Hrun.
    destruct Hbs as [-> | (-> & Havo'')].
    + exact (blockdone_end wbits (marker_sc f s'') fed f c t1
               (marker_writes_open _ _ _ _ _ _ _ f Hw'' Hla'' Hma'' Hml'' Hbs'' Hf) Hf4 Hrun).
    + exact (ret_open wbits s'' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw'') Hrun).
  - exact (ret_open wbits s' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw') Hrun).
Qed.

Theorem body_marker_fast : FastWalkSpec ->
  forall wbits s fed f c t1,
    m2_open wbits s fed -> mk_flush2 f -> cfg_func (dg_level (d_cfg s)) = DfFast ->
    deflate_body f s = DfRet c t1 -> m2_open wbits t1 fed /\ c = Z_OK.
Proof.
  intros HW wbits s fed f c t1 Ho Hf Hfast Hb.
  pose proof Ho as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Eb : deflate_body f s = deflate_run f s).
  { unfold deflate_body. cbv zeta. rewrite Hst.
    replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    cbn [andb]. cbv iota. rewrite Hst.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
    reflexivity. }
  rewrite Eb in Hb.
  exact (run_marker_fast HW wbits s fed f c t1 Ho Hf Hfast Hb).
Qed.

Theorem m2_marker_call_fast : FastWalkSpec ->
  forall wbits t fed extra ao f c t1,
    m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> mk_flush2 f ->
    cfg_func (dg_level (d_cfg t)) = DfFast ->
    deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    m2_open wbits t1 (fed ++ extra) /\ c <> Z_STREAM_END.
Proof.
  intros HW wbits t fed extra ao f c t1 Ho Hex Hao Hf Hfast Hd.
  pose proof (m2_open_ncr _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Hcf : cfg_func (dg_level (d_cfg t0)) = DfFast) by exact Hfast.
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->|[->| ->]]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (m2_open_lastflush _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (m2_open_flush_pending _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0); cbv iota in Hd.
    + injection Hd as <- <-. split; [exact (m2_open_lastflush _ _ _ _ Ho2) | discriminate].
    + destruct (body_marker_fast HW wbits _ _ f c t1 Ho2 Hf
                  ltac:(rewrite (proj1 (proj2 (flush_pending_frame (setD_lastflush f t0)))); exact Hcf) Hd)
        as (Ho' & ->).
      split; [exact Ho' | discriminate].
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)); cbv iota in Hd.
    + injection Hd as <- <-. split; [exact Ho1 | discriminate].
    + destruct (body_marker_fast HW wbits _ _ f c t1 Ho1 Hf Hcf Hd) as (Ho' & ->).
      split; [exact Ho' | discriminate].
Qed.
