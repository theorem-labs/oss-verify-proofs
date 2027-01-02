(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/BOBB/Zg_wrapB.v from live:BOBB/Zg_wrapB.v, source md5                                  *)
(* H-both B1 (pc-deflate): ds_wrap through one body of deflate_slow's and deflate_fast's loops.  P's SCFGg no longer
   carries ds_wrap <> 2 (gzio's patch 100: P's read_buf model has the crc32 arm), but B's read_buf walks
   (slowA_fillg, fastA_fill) still take it, so B's loops (Zg_slowA, Zg_fastA) thread the fact themselves. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma SF_wrapB : forall s s', SF s' = SF s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' E. unfold SF in E. congruence. Qed.

Lemma fbo_wrapB : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof.
  intros X last. pose proof (PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Ew) & _ & _). exact Ew.
Qed.

Lemma fill_wrapB : forall X flush, ds_wrap (fst (st_fill X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold st_fill. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [LT|GE]; [|reflexivity].
  pose proof (fw_rest_fill_window X) as R. unfold fw_rest in R.
  assert (E : ds_wrap (fill_window X) = ds_wrap X) by congruence.
  cbv zeta. destruct (_ && _); [exact E|]. destruct (_ =? 0); exact E.
Qed.

(** deflate_slow: [st_decide] and one body [st_sbody] *)
Lemma decide_wrapB : forall X4, ds_wrap (fst (st_decide X4)) = ds_wrap X4.
Proof.
  intros X4. unfold st_decide. destruct (dist_cond X4).
  - rewrite st_bflush_fst. pose proof (SF_wrapB _ _ (SF_st_sdist' X4)) as E.
    destruct (snd (st_sdist X4)); [rewrite fbo_wrapB|]; exact E.
  - destruct (negb (ds_match_available X4 =? 0)).
    + rewrite st_slit_eq. cbv zeta. cbn [fst]. pose proof (SF_wrapB _ _ (SF_slit1 X4)) as E1.
      destruct (ds_sym_next X4 + 3 =? ds_sym_end X4); rewrite (SF_wrapB _ _ (SF_ltail_st _)); [rewrite fbo_wrapB|];
        exact E1.
    + rewrite st_avail_eq. cbn [fst]. exact (SF_wrapB _ _ (SF_avail0_st _)).
Qed.

Lemma sbody_wrapB : forall X flush, ds_wrap (fst (st_sbody X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold st_sbody. pose proof (fill_wrapB X flush) as E1.
  destruct (snd (st_fill X flush)) as [o|]; cbn [fst]; [exact E1|].
  set (X1 := fst (st_fill X flush)) in *. clearbody X1.
  destruct (Z_lt_le_dec (ds_lookahead X1) 3) as [LO|HI].
  - rewrite (st_srest_lo X1 LO), decide_wrapB.
    assert (E : SF (st_lm (prev_st X1) 0) = SF X1) by (rewrite SF_st_lm; apply SF_prev_st).
    rewrite (SF_wrapB _ _ E). exact E1.
  - rewrite (st_srest_hi X1 HI), decide_wrapB.
    assert (E : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    rewrite (SF_wrapB _ _ E). exact E1.
Qed.

(** deflate_fast: one body [st_body] *)
Lemma fbody_wrapB : forall X flush, ds_wrap (fst (st_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite st_body_eq2. pose proof (fill_wrapB X flush) as E1.
  destruct (snd (st_fill X flush)) as [o|]; cbn [fst]; [exact E1|].
  set (X1 := fst (st_fill X flush)) in *. clearbody X1. unfold st_rest.
  set (X3 := st_match (fst (st_hash X1)) (snd (st_hash X1))) in *.
  assert (E3 : SF X3 = SF X1) by (unfold X3; rewrite SF_st_match; apply SF_st_hash). clearbody X3.
  pose proof (SF_st_tally X3) as E7. set (X7 := fst (st_tally X3)) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E3).
  rewrite st_bflush_fst. destruct (snd (st_tally X3)); [rewrite fbo_wrapB|]; rewrite (SF_wrapB _ _ E71); exact E1.
Qed.
