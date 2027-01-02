(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): dispatch of the two models commutes with the translation at
   every state whose mode is not CHECK (CHECK's adler update needs the check invariant, done separately). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrArmsB Core.M0J.TrArmsC Core.M0J.TrArmsD.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(* the spec side's mode tests in Z/ terms: its projections of the translation, its constants (the same numbers) *)
Ltac modes_to_Z :=
  change ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD with ubsan_halts.Z.InflateState.HEAD; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.FLAGS with ubsan_halts.Z.InflateState.FLAGS; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.TIME with ubsan_halts.Z.InflateState.TIME; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.OS with ubsan_halts.Z.InflateState.OS;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.EXLEN with ubsan_halts.Z.InflateState.EXLEN; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.EXTRA with ubsan_halts.Z.InflateState.EXTRA; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.NAME with ubsan_halts.Z.InflateState.NAME;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.COMMENT with ubsan_halts.Z.InflateState.COMMENT; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.HCRC with ubsan_halts.Z.InflateState.HCRC; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.DICTID with ubsan_halts.Z.InflateState.DICTID;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.DICT with ubsan_halts.Z.InflateState.DICT; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE with ubsan_halts.Z.InflateState.TYPE; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.TYPEDO with ubsan_halts.Z.InflateState.TYPEDO;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.STORED with ubsan_halts.Z.InflateState.STORED; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.COPY_ with ubsan_halts.Z.InflateState.COPY_; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.COPY with ubsan_halts.Z.InflateState.COPY;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.TABLE with ubsan_halts.Z.InflateState.TABLE; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.LENLENS with ubsan_halts.Z.InflateState.LENLENS; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.CODELENS with ubsan_halts.Z.InflateState.CODELENS;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.LEN_ with ubsan_halts.Z.InflateState.LEN_; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.LEN with ubsan_halts.Z.InflateState.LEN; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.LENEXT with ubsan_halts.Z.InflateState.LENEXT; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.DIST with ubsan_halts.Z.InflateState.DIST;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.DISTEXT with ubsan_halts.Z.InflateState.DISTEXT; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.MATCH with ubsan_halts.Z.InflateState.MATCH; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.LIT with ubsan_halts.Z.InflateState.LIT;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.CHECK with ubsan_halts.Z.InflateState.CHECK; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.LENGTH with ubsan_halts.Z.InflateState.LENGTH; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.DONE with ubsan_halts.Z.InflateState.DONE; change
    ubsan_halts.ZlibSpec.zmodel.InflateState.BAD with ubsan_halts.Z.InflateState.BAD;
  change ubsan_halts.ZlibSpec.zmodel.InflateState.MEM with ubsan_halts.Z.InflateState.MEM.

Lemma tr_dispatch_nc : forall iv flush w, ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) <>
  ubsan_halts.Z.InflateState.CHECK ->
  trAR idu (ubsan_halts.Z.InflateArms.dispatch iv flush w) = ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch (trIV iv)
    flush (trW w).
Proof.
  intros iv flush [s c r] HM. cbn [ubsan_halts.Z.InflateState.w_s] in HM.
  unfold ubsan_halts.Z.InflateArms.dispatch, ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch,
    ubsan_halts.Z.InflateState.abind, ubsan_halts.ZlibSpec.zmodel.InflateState.abind, ubsan_halts.Z.InflateState.gs,
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs. cbn [trW ubsan_halts.Z.InflateState.w_s
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_s]. cbv beta zeta.
  rewrite tr_is_mode. modes_to_Z.
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.HEAD); [apply tr_arm_HEAD|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.FLAGS); [apply tr_arm_FLAGS|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TIME); [apply tr_arm_TIME|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.OS); [apply tr_arm_OS|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.EXLEN); [apply tr_arm_EXLEN|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.EXTRA); [apply tr_arm_EXTRA|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.NAME); [apply tr_arm_NAME|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.COMMENT); [apply tr_arm_COMMENT|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.HCRC); [apply tr_arm_HCRC|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.DICTID); [apply tr_arm_DICTID|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.DICT); [apply tr_arm_DICT|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE); [apply tr_arm_TYPE|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPEDO); [apply tr_arm_TYPEDO|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.STORED); [apply tr_arm_STORED|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.COPY_); [apply tr_arm_COPY_|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.COPY); [apply tr_arm_COPY|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TABLE); [apply tr_arm_TABLE|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LENLENS); [apply tr_arm_LENLENS|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.CODELENS); [apply tr_arm_CODELENS|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LEN_); [apply tr_arm_LEN_|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LEN); [apply tr_arm_LEN|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LENEXT); [apply tr_arm_LENEXT|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.DIST); [apply tr_arm_DIST|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.DISTEXT); [apply tr_arm_DISTEXT|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.MATCH); [apply tr_arm_MATCH|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LIT); [apply tr_arm_LIT|].
  destruct (Z.eqb_spec (ubsan_halts.Z.InflateState.is_mode s) ubsan_halts.Z.InflateState.CHECK); [exfalso; exact (HM
    e)|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.LENGTH); [apply tr_arm_LENGTH|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.DONE); [apply tr_arm_DONE|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.BAD); [apply tr_arm_BAD|].
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.MEM); [apply tr_arm_MEM|].
  apply tr_arm_SYNC.
Qed.
