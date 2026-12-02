(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b), batch 2: the stored / type / dictionary / gzip-header arms,
   the decoders, name scanning (scan_zero). Known lemmas are found by head pattern (hint db amrdb), so a lemma for one
   arm is never tried by unification against another arm's text. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1.
Open Scope Z_scope.
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model ZC.adler32_model SC.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).
Local Notation idb := (fun x : bool => x).

Create HintDb amrdb.
#[global] Hint Extern 1 (AMR _ ZA.PULLBYTE _) => exact tr_PULLBYTE : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.NEEDBITS _) _) => apply tr_NEEDBITS : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.NEEDBITS_k _ _) _) => apply tr_NEEDBITS_k : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.BITS _) _) => apply tr_BITS : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.HOLD _) => exact tr_HOLD : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.DROPBITS _) _) => apply tr_DROPBITS : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.INITBITS _) => exact tr_INITBITS : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.BYTEBITS _) => exact tr_BYTEBITS : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.set_mode _) _) => apply tr_set_mode : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.set_msg _) _) => apply tr_set_msg : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.go_bad _) _) => apply tr_go_bad : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.set_adler_check _) _) => apply tr_set_adler_check : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.CRC2 _) _) => apply tr_CRC2 : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.CRC4 _) _) => apply tr_CRC4 : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.crc_input _) _) => apply tr_crc_input : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.set_back _ _) _) => apply tr_set_back : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.add_back _ _) _) => apply tr_add_back : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_DONE _) => exact tr_arm_DONE : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_BAD _) => exact tr_arm_BAD : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_MEM _) => exact tr_arm_MEM : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_SYNC _) => exact tr_arm_SYNC : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_LENGTH _) => exact tr_arm_LENGTH : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_LIT _) => exact tr_arm_LIT : amrdb.
#[global] Hint Extern 1 (AMR _ ZA.arm_COPY _) => exact tr_arm_COPY : amrdb.

Ltac amr_known ::= solve [ eauto 1 with amrdb nocore ].

Lemma tr_DECODE1 : forall p n, AMR idz (ZA.DECODE1 p n) (SA.DECODE1 (trCP p) n).
Proof. intros p n. apply tr_DECODE_k. Qed.
Lemma tr_DECODE2 : forall p last, AMR idz (ZA.DECODE2 p last) (SA.DECODE2 (trCP p) last).
Proof. intros p last. apply tr_DECODE_k. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.DECODE1 _ _) _) => apply tr_DECODE1 : amrdb.
#[global] Hint Extern 1 (AMR _ (ZA.DECODE2 _ _) _) => apply tr_DECODE2 : amrdb.

Lemma tr_set_lens : forall i v, AMR idu (ZA.set_lens i v) (SA.set_lens i v).
Proof. intros i v. apply AMR_us. lf. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.set_lens _ _) _) => apply tr_set_lens : amrdb.

Lemma tr_scan_zero_fun : ZA.scan_zero = SA.scan_zero.
Proof.
  apply functional_extensionality. intros input. apply functional_extensionality. intros next.
  apply functional_extensionality. intros have. unfold ZA.scan_zero, SA.scan_zero.
  apply (tr_loopZ (fun x : Z * Z => x)). intros [c l]. split; reflexivity.
Qed.

Lemma tr_arm_COPY_ : AMR idu ZA.arm_COPY_ SA.arm_COPY_.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_COPY_ _) => exact tr_arm_COPY_ : amrdb.

Lemma tr_arm_STORED : forall iv flush, AMR idu (ZA.arm_STORED iv flush) (SA.arm_STORED (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_STORED _ _) _) => apply tr_arm_STORED : amrdb.

Lemma tr_arm_TYPEDO : forall iv flush, AMR idu (ZA.arm_TYPEDO iv flush) (SA.arm_TYPEDO (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_TYPEDO _ _) _) => apply tr_arm_TYPEDO : amrdb.

Lemma tr_arm_TYPE : forall iv flush, AMR idu (ZA.arm_TYPE iv flush) (SA.arm_TYPE (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_TYPE _ _) _) => apply tr_arm_TYPE : amrdb.

Lemma tr_arm_DICT : forall iv flush, AMR idu (ZA.arm_DICT iv flush) (SA.arm_DICT (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_DICT _ _) _) => apply tr_arm_DICT : amrdb.

Lemma tr_arm_DICTID : forall iv flush, AMR idu (ZA.arm_DICTID iv flush) (SA.arm_DICTID (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_DICTID _ _) _) => apply tr_arm_DICTID : amrdb.

Lemma tr_arm_HCRC : AMR idu ZA.arm_HCRC SA.arm_HCRC.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_HCRC _) => exact tr_arm_HCRC : amrdb.

Lemma tr_name_like : forall flag, AMR idb (ZA.name_like flag) (SA.name_like flag).
Proof.
  intros flag. unfold ZA.name_like, SA.name_like.
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros s; trv; cbv beta].
  apply AMR_if; [lf| |amr].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros r; trv; cbv beta].
  apply AMR_if; [lf| amr|].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros w; trv; cbv beta].
  rewrite <- tr_scan_zero_fun. autorewrite with tr. destruct (ZA.scan_zero _ _ _) as [copy len]. amr.
Qed.
#[global] Hint Extern 1 (AMR _ (ZA.name_like _) _) => apply tr_name_like : amrdb.

Lemma tr_arm_COMMENT : AMR idu ZA.arm_COMMENT SA.arm_COMMENT.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_COMMENT _) => exact tr_arm_COMMENT : amrdb.

Lemma tr_arm_NAME : AMR idu ZA.arm_NAME SA.arm_NAME.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_NAME _) => exact tr_arm_NAME : amrdb.

Lemma tr_arm_EXTRA : AMR idu ZA.arm_EXTRA SA.arm_EXTRA.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_EXTRA _) => exact tr_arm_EXTRA : amrdb.

Lemma tr_arm_EXLEN : AMR idu ZA.arm_EXLEN SA.arm_EXLEN.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_EXLEN _) => exact tr_arm_EXLEN : amrdb.

Lemma tr_arm_OS : AMR idu ZA.arm_OS SA.arm_OS.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_OS _) => exact tr_arm_OS : amrdb.

Lemma tr_arm_TIME : AMR idu ZA.arm_TIME SA.arm_TIME.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_TIME _) => exact tr_arm_TIME : amrdb.

Lemma tr_arm_FLAGS : AMR idu ZA.arm_FLAGS SA.arm_FLAGS.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.arm_FLAGS _) => exact tr_arm_FLAGS : amrdb.
