(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_DReset: deflateReset's model facts at [GzDA.Br_qzd.dinvq], at the ASan root

    GzAInst/GzDRstA (the dreset_cspecA bridge) takes three facts about the model at the instance's invariant as
    section hypotheses; here they are at [dinvq] without GzDA/DA_PathBr or Br_qz (which Require the plain machine
    stack):
    - [dinvq_dr_ok]: DR_OK, the fields deflateReset_proofG_gz takes (state check, wrap 2 / -2, level, sizes) and the
      nonnegative fields [phi] reads;
    - [dinvq_reset_q]: DR_DINV, deflateReset keeps [dinvq] (GzDA/Br_reset's [dinv_reset_g4] and GzDA/Br_qz's
      [rst_QZ], copied);
    - [dinvq_reset_live]: DR_LIVE, a reset stream is not finished (GZIP_STATE).
    (.) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay RefDeflateRel RefDeflSafeI1 RefDeflSafeL1 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_reset Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require DAA_Dinvq.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dinvq_dr_ok : forall x, dinvq x ->
  deflateStateCheck x = false /\ (ds_wrap x = 2 \/ ds_wrap x = -2) /\ 0 <= ds_level x <= 9
  /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768
  /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Proof.
  intros x HQ. pose proof (DAA_Dinvq.dinvq_fld x HQ) as (_ & LA & SN & MA).
  destruct HQ as (((W & _) & P & WS & HS & _) & _).
  split; [exact (df_status _ W)|]. split; [exact (PATG4_wrap2 _ P)|]. split; [exact (df_level _ W)|].
  split; [exact WS|]. split; [exact HS|]. split; [exact LA|]. split; [exact SN | exact MA].
Qed.

(** GzDA/Br_qz's [rst_QZ]: deflateReset and deflateInit2_ give [QZ] (a fresh stream) *)
Lemma rst_QZ : forall s, dwf s -> QZ (rst s).
Proof.
  intros s D. pose proof (df_hl _ D) as Hhl.
  constructor.
  - intros _. rewrite rst_prev_length, rst_match_length. split; [unfold MIN_MATCH; lia|]. split; [unfold MIN_MATCH; lia|]. split.
    + intros _. apply CHAIN_heads0. intros h Hh. rewrite rst_hash_size in Hh. rewrite rst_head.
      exact (cleared_get _ _ h Hhl Hh).
    + intros C. rewrite rst_matches in C. discriminate C.
  - intros _. rewrite rst_prev_length, rst_match_length. unfold MIN_MATCH. lia.
  - intros _ _. rewrite rst_prev_length, rst_match_length. unfold MIN_MATCH. lia.
  - left. split; [apply rst_match_available | apply rst_sym_next].
  - intros _. unfold PRI.
    rewrite rst_lookahead, rst_strstart, rst_block_start, rst_sym_next, rst_match_available, rst_match_length.
    repeat split; reflexivity.
Qed.

Theorem dinvq_reset_q : forall x, dinvq x -> dinvq (fst (deflateReset x)).
Proof.
  intros x [HI _]. split; [exact (dinv_reset_g4 x HI)|].
  destruct HI as (HDD & P & _). rewrite (dreset_eq4 x (df_status _ (proj1 HDD)) P). exact (rst_QZ x (proj1 HDD)).
Qed.

Theorem dinvq_reset_live : forall x, dinvq x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.
Proof.
  intros x [(HDD & P & _) _]. rewrite (dreset_eq4 x (df_status _ (proj1 HDD)) P). cbn [fst].
  rewrite rst_status. discriminate.
Qed.
