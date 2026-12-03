(* unit-d           , M0 inflate / route (A) phase (b): dispatch of the two models commutes with the translation at
   every state whose mode is not CHECK (CHECK's adler update needs the check invariant, done separately). *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsD.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(* the spec side's mode tests in Z/ terms: its projections of the translation, its constants (the same numbers) *)
Ltac modes_to_Z :=
  change SS.HEAD with ZS.HEAD; change SS.FLAGS with ZS.FLAGS; change SS.TIME with ZS.TIME; change SS.OS with ZS.OS;
  change SS.EXLEN with ZS.EXLEN; change SS.EXTRA with ZS.EXTRA; change SS.NAME with ZS.NAME;
  change SS.COMMENT with ZS.COMMENT; change SS.HCRC with ZS.HCRC; change SS.DICTID with ZS.DICTID;
  change SS.DICT with ZS.DICT; change SS.TYPE with ZS.TYPE; change SS.TYPEDO with ZS.TYPEDO;
  change SS.STORED with ZS.STORED; change SS.COPY_ with ZS.COPY_; change SS.COPY with ZS.COPY;
  change SS.TABLE with ZS.TABLE; change SS.LENLENS with ZS.LENLENS; change SS.CODELENS with ZS.CODELENS;
  change SS.LEN_ with ZS.LEN_; change SS.LEN with ZS.LEN; change SS.LENEXT with ZS.LENEXT; change SS.DIST with ZS.DIST;
  change SS.DISTEXT with ZS.DISTEXT; change SS.MATCH with ZS.MATCH; change SS.LIT with ZS.LIT;
  change SS.CHECK with ZS.CHECK; change SS.LENGTH with ZS.LENGTH; change SS.DONE with ZS.DONE; change SS.BAD with ZS.BAD;
  change SS.MEM with ZS.MEM.

Lemma tr_dispatch_nc : forall iv flush w, ZS.is_mode (ZS.w_s w) <> ZS.CHECK ->
  trAR idu (ZA.dispatch iv flush w) = SA.dispatch (trIV iv) flush (trW w).
Proof.
  intros iv flush [s c r] HM. cbn [ZS.w_s] in HM.
  unfold ZA.dispatch, SA.dispatch, ZS.abind, SS.abind, ZS.gs, SS.gs. cbn [trW ZS.w_s SS.w_s]. cbv beta zeta.
  rewrite tr_is_mode. modes_to_Z.
  destruct (ZS.is_mode s =? ZS.HEAD); [apply tr_arm_HEAD|].
  destruct (ZS.is_mode s =? ZS.FLAGS); [apply tr_arm_FLAGS|].
  destruct (ZS.is_mode s =? ZS.TIME); [apply tr_arm_TIME|].
  destruct (ZS.is_mode s =? ZS.OS); [apply tr_arm_OS|].
  destruct (ZS.is_mode s =? ZS.EXLEN); [apply tr_arm_EXLEN|].
  destruct (ZS.is_mode s =? ZS.EXTRA); [apply tr_arm_EXTRA|].
  destruct (ZS.is_mode s =? ZS.NAME); [apply tr_arm_NAME|].
  destruct (ZS.is_mode s =? ZS.COMMENT); [apply tr_arm_COMMENT|].
  destruct (ZS.is_mode s =? ZS.HCRC); [apply tr_arm_HCRC|].
  destruct (ZS.is_mode s =? ZS.DICTID); [apply tr_arm_DICTID|].
  destruct (ZS.is_mode s =? ZS.DICT); [apply tr_arm_DICT|].
  destruct (ZS.is_mode s =? ZS.TYPE); [apply tr_arm_TYPE|].
  destruct (ZS.is_mode s =? ZS.TYPEDO); [apply tr_arm_TYPEDO|].
  destruct (ZS.is_mode s =? ZS.STORED); [apply tr_arm_STORED|].
  destruct (ZS.is_mode s =? ZS.COPY_); [apply tr_arm_COPY_|].
  destruct (ZS.is_mode s =? ZS.COPY); [apply tr_arm_COPY|].
  destruct (ZS.is_mode s =? ZS.TABLE); [apply tr_arm_TABLE|].
  destruct (ZS.is_mode s =? ZS.LENLENS); [apply tr_arm_LENLENS|].
  destruct (ZS.is_mode s =? ZS.CODELENS); [apply tr_arm_CODELENS|].
  destruct (ZS.is_mode s =? ZS.LEN_); [apply tr_arm_LEN_|].
  destruct (ZS.is_mode s =? ZS.LEN); [apply tr_arm_LEN|].
  destruct (ZS.is_mode s =? ZS.LENEXT); [apply tr_arm_LENEXT|].
  destruct (ZS.is_mode s =? ZS.DIST); [apply tr_arm_DIST|].
  destruct (ZS.is_mode s =? ZS.DISTEXT); [apply tr_arm_DISTEXT|].
  destruct (ZS.is_mode s =? ZS.MATCH); [apply tr_arm_MATCH|].
  destruct (ZS.is_mode s =? ZS.LIT); [apply tr_arm_LIT|].
  destruct (Z.eqb_spec (ZS.is_mode s) ZS.CHECK); [exfalso; exact (HM e)|].
  destruct (ZS.is_mode s =? ZS.LENGTH); [apply tr_arm_LENGTH|].
  destruct (ZS.is_mode s =? ZS.DONE); [apply tr_arm_DONE|].
  destruct (ZS.is_mode s =? ZS.BAD); [apply tr_arm_BAD|].
  destruct (ZS.is_mode s =? ZS.MEM); [apply tr_arm_MEM|].
  apply tr_arm_SYNC.
Qed.
