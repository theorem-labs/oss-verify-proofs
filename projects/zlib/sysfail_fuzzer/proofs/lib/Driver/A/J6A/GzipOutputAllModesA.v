(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipMemcpyRegistersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCtxA GzipOutputCursorA GzipOutputLoopA
  GzipOutputStoredA GzipOutputCopyA GzipOutputBadDoneA
  GzipOutputOutOfMemoryA GzipOutputLiteralA GzipOutputMatchA
  GzipOutputLengthExtraA GzipOutputDistanceA GzipOutputDistanceExtraA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzHdA15A GzipOutputGzExtA5A GzipOutputGzExtA4A
  GzipOutputGzNamA5A GzipOutputGzComA5A GzipOutputGzHcrcA4A
  GzipOutputG1DiA4A GzipOutputG1TdA6A GzipOutputG1ChA7A GzipOutputG1LnA2A.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzipOutputCtxA.
Module N := GzipOutputCursorA.
Module L := GzipOutputLoopA.

Definition modes := [STORED; COPY_; COPY; LENEXT; DIST; DISTEXT; LIT; MATCH; BAD; DONE; MEM; SYNC].
Definition headers := [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; DICT; TYPE; TYPEDO; CHECK; LENGTH].

Section Decoder.
  Context {fx : FPState} {rc : runConstT}.

  Lemma available m : In m modes -> N.arm_stmtAN m.
  Proof.
    intros member. repeat (destruct member as [<-|member]; [shelve|]). contradiction.
    Unshelve.
    - exact (GzipOutputStoredA.stored_armA_N GzipMemcpyRegistersA.asan_memcpy_run6aFk_ok).
    - exact (GzipOutputCopyA.copyu_armA_N GzipMemcpyRegistersA.asan_memcpy_run6aFk_ok).
    - exact (GzipOutputCopyA.copy_armA_N GzipMemcpyRegistersA.asan_memcpy_run6aFk_ok).
    - exact GzipOutputLengthExtraA.lenext_armA_N.
    - exact GzipOutputDistanceA.dist_armA_N.
    - exact GzipOutputDistanceExtraA.distext_armA_N.
    - apply N.arm_stmtAN_of, GzipOutputLiteralA.lit_armA.
    - apply N.arm_stmtAN_of, GzipOutputMatchA.match_armA.
    - apply N.arm_stmtAN_of, GzipOutputBadDoneA.arm_BAD_simA.
    - apply N.arm_stmtAN_of, GzipOutputBadDoneA.arm_DONE_simA.
    - apply N.arm_stmtAN_of, GzipOutputOutOfMemoryA.mem_armA.
    - apply N.arm_stmtAN_of. intros v rng w regs mem context footprint at_mode (_ & locals & _) inv.
      unfold C.LXA in locals. cbv zeta in locals. destruct locals as (_ & _ & live & _).
      exfalso. exact (live at_mode).
  Qed.

  Lemma header_mode m : In m headers -> N.arm_stmtA0TN m.
  Proof.
    intros member. repeat (destruct member as [<-|member]; [shelve|]). contradiction.
    Unshelve.
    - exact GzipOutputGzHdA15A.arm_HEAD_simAT_N.
    - exact GzipOutputGzExtA5A.arm_FLAGS_simAT_N.
    - exact GzipOutputGzExtA5A.arm_TIME_simAT_N.
    - exact GzipOutputGzExtA5A.arm_OS_simAT_N.
    - exact GzipOutputGzExtA5A.arm_EXLEN_simAT_N.
    - exact GzipOutputGzExtA4A.arm_EXTRA_simAT_N.
    - exact GzipOutputGzNamA5A.arm_NAME_simAT_N.
    - exact GzipOutputGzComA5A.arm_COMMENT_simAT_N.
    - apply N.arm_stmtA0TN_of_A0N, GzipOutputGzHcrcA4A.arm_HCRC_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipOutputG1DiA4A.arm_DICTID_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipOutputG1DiA4A.arm_DICT_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipOutputG1TdA6A.arm_TYPE_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipOutputG1TdA6A.arm_TYPEDO_simA_N.
    - apply N.arm_stmtA0TN_of_TN, GzipOutputG1ChA7A.arm_CHECK_simAT_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipOutputG1LnA2A.arm_LENGTH_simA_N.
  Qed.

  Lemma covered hp m : In m modes \/ In m headers -> N.arm_stmtA0THN hp m.
  Proof.
    intros [normal|header].
    - apply N.arm_stmtA0THN_of_TN, N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, available, normal.
    - apply N.arm_stmtA0THN_of_TN, header_mode, header.
  Qed.

  Theorem loop_from_remaining hp :
    (forall m, HEAD <= m <= SYNC -> ~ In m modes -> ~ In m headers -> N.arm_stmtA0THN hp m) -> L.loop_stmtATH hp.
  Proof.
    intros remaining. apply L.inf_loop_simATH. intros m bounds.
    destruct (in_dec Z.eq_dec m modes) as [normal|other].
    - apply covered. now left.
    - destruct (in_dec Z.eq_dec m headers) as [head|rest].
      + apply covered. now right.
      + exact (remaining m bounds other rest).
  Qed.

  Theorem loop_at_origin hp :
    (forall m, HEAD <= m <= SYNC -> ~ In m modes -> ~ In m headers -> L.origin_arm hp m) ->
    L.origin_loop hp.
  Proof.
    intros remaining. apply L.origin_loop_proof. intros m bounds.
    destruct (in_dec Z.eq_dec m modes) as [normal|other].
    - apply L.origin_of_cursor, covered. now left.
    - destruct (in_dec Z.eq_dec m headers) as [header|rest].
      + apply L.origin_of_cursor, covered. now right.
      + exact (remaining m bounds other rest).
  Qed.
End Decoder.
