(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryCtxAU GzipBoundaryCursorAU GzipBoundaryLoopAU
  GzipBoundaryStoredAU GzipBoundaryCopyAU GzipBoundaryBadDoneAU
  GzipBoundaryOutOfMemoryAU GzipBoundaryLiteralAU GzipBoundaryMatchAU
  GzipBoundaryLengthExtraAU GzipBoundaryDistanceAU GzipBoundaryDistanceExtraAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzHdA15AU GzipBoundaryGzExtA5AU GzipBoundaryGzExtA4AU
  GzipBoundaryGzNamA5AU GzipBoundaryGzComA5AU GzipBoundaryGzHcrcA4AU
  GzipBoundaryG1DiA4AU GzipBoundaryG1TdA6AU GzipBoundaryG1ChA7AU GzipBoundaryG1LnA2AU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzipBoundaryCtxAU.
Module N := GzipBoundaryCursorAU.
Module L := GzipBoundaryLoopAU.

Definition modes := [STORED; COPY_; COPY; LENEXT; DIST; DISTEXT; LIT; MATCH; BAD; DONE; MEM; SYNC].
Definition headers := [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; DICT; TYPE; TYPEDO; CHECK; LENGTH].

Section Decoder.
  Context {fx : FPState} {rc : runConstT}.

  Lemma available m : In m modes -> N.arm_stmtAN m.
  Proof.
    intros member. repeat (destruct member as [<-|member]; [shelve|]). contradiction.
    Unshelve.
    - exact (GzipBoundaryStoredAU.stored_armA_N AsanCalleeFk6a.asan_memcpy_run6aFk_ok).
    - exact (GzipBoundaryCopyAU.copyu_armA_N AsanCalleeFk6a.asan_memcpy_run6aFk_ok).
    - exact (GzipBoundaryCopyAU.copy_armA_N AsanCalleeFk6a.asan_memcpy_run6aFk_ok).
    - exact GzipBoundaryLengthExtraAU.lenext_armA_N.
    - exact GzipBoundaryDistanceAU.dist_armA_N.
    - exact GzipBoundaryDistanceExtraAU.distext_armA_N.
    - apply N.arm_stmtAN_of, GzipBoundaryLiteralAU.lit_armA.
    - apply N.arm_stmtAN_of, GzipBoundaryMatchAU.match_armA.
    - apply N.arm_stmtAN_of, GzipBoundaryBadDoneAU.arm_BAD_simA.
    - apply N.arm_stmtAN_of, GzipBoundaryBadDoneAU.arm_DONE_simA.
    - apply N.arm_stmtAN_of, GzipBoundaryOutOfMemoryAU.mem_armA.
    - apply N.arm_stmtAN_of. intros v rng w regs mem context footprint at_mode (_ & locals & _) inv.
      unfold C.LXA in locals. cbv zeta in locals. destruct locals as (_ & _ & live & _).
      exfalso. exact (live at_mode).
  Qed.

  Lemma header_mode m : In m headers -> N.arm_stmtA0TN m.
  Proof.
    intros member. repeat (destruct member as [<-|member]; [shelve|]). contradiction.
    Unshelve.
    - exact GzipBoundaryGzHdA15AU.arm_HEAD_simAT_N.
    - exact GzipBoundaryGzExtA5AU.arm_FLAGS_simAT_N.
    - exact GzipBoundaryGzExtA5AU.arm_TIME_simAT_N.
    - exact GzipBoundaryGzExtA5AU.arm_OS_simAT_N.
    - exact GzipBoundaryGzExtA5AU.arm_EXLEN_simAT_N.
    - exact GzipBoundaryGzExtA4AU.arm_EXTRA_simAT_N.
    - exact GzipBoundaryGzNamA5AU.arm_NAME_simAT_N.
    - exact GzipBoundaryGzComA5AU.arm_COMMENT_simAT_N.
    - apply N.arm_stmtA0TN_of_A0N, GzipBoundaryGzHcrcA4AU.arm_HCRC_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipBoundaryG1DiA4AU.arm_DICTID_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipBoundaryG1DiA4AU.arm_DICT_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipBoundaryG1TdA6AU.arm_TYPE_simA_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipBoundaryG1TdA6AU.arm_TYPEDO_simA_N.
    - apply N.arm_stmtA0TN_of_TN, GzipBoundaryG1ChA7AU.arm_CHECK_simAT_N.
    - apply N.arm_stmtA0TN_of_TN, N.arm_stmtATN_of_N, GzipBoundaryG1LnA2AU.arm_LENGTH_simA_N.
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
