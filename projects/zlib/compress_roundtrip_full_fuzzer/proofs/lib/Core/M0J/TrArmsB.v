(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b), batch 2: the stored / type / dictionary / gzip-header arms,
   the decoders, name scanning (scan_zero). Known lemmas are found by head pattern (hint db amrdb), so a lemma for one
   arm is never tried by unification against another arm's text. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0 Core.M0J.TrArms1.
Open Scope Z_scope.
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model
  ubsan_halts.Z.ZChecksum.adler32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).
Local Notation idb := (fun x : bool => x).

Create HintDb amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.PULLBYTE _) => exact tr_PULLBYTE : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.NEEDBITS _) _) => apply tr_NEEDBITS : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.NEEDBITS_k _ _) _) => apply tr_NEEDBITS_k : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.BITS _) _) => apply tr_BITS : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.HOLD _) => exact tr_HOLD : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.DROPBITS _) _) => apply tr_DROPBITS : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.INITBITS _) => exact tr_INITBITS : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.BYTEBITS _) => exact tr_BYTEBITS : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.set_mode _) _) => apply tr_set_mode : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.set_msg _) _) => apply tr_set_msg : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.go_bad _) _) => apply tr_go_bad : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.set_adler_check _) _) => apply tr_set_adler_check : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.CRC2 _) _) => apply tr_CRC2 : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.CRC4 _) _) => apply tr_CRC4 : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.crc_input _) _) => apply tr_crc_input : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.set_back _ _) _) => apply tr_set_back : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.add_back _ _) _) => apply tr_add_back : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_DONE _) => exact tr_arm_DONE : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_BAD _) => exact tr_arm_BAD : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_MEM _) => exact tr_arm_MEM : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_SYNC _) => exact tr_arm_SYNC : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_LENGTH _) => exact tr_arm_LENGTH : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_LIT _) => exact tr_arm_LIT : amrdb.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_COPY _) => exact tr_arm_COPY : amrdb.

Ltac amr_known ::= solve [ eauto 1 with amrdb nocore ].

Lemma tr_DECODE1 : forall p n, AMR idz (ubsan_halts.Z.InflateArms.DECODE1 p n)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.DECODE1 (trCP p) n).
Proof. intros p n. apply tr_DECODE_k. Qed.
Lemma tr_DECODE2 : forall p last, AMR idz (ubsan_halts.Z.InflateArms.DECODE2 p last)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.DECODE2 (trCP p) last).
Proof. intros p last. apply tr_DECODE_k. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.DECODE1 _ _) _) => apply tr_DECODE1 : amrdb.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.DECODE2 _ _) _) => apply tr_DECODE2 : amrdb.

Lemma tr_set_lens : forall i v, AMR idu (ubsan_halts.Z.InflateArms.set_lens i v)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_lens i v).
Proof. intros i v. apply AMR_us. lf. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.set_lens _ _) _) => apply tr_set_lens : amrdb.

Lemma tr_scan_zero_fun : ubsan_halts.Z.InflateArms.scan_zero = ubsan_halts.ZlibSpec.zmodel.InflateArms.scan_zero.
Proof.
  apply functional_extensionality. intros input. apply functional_extensionality. intros next.
  apply functional_extensionality. intros have. unfold ubsan_halts.Z.InflateArms.scan_zero,
    ubsan_halts.ZlibSpec.zmodel.InflateArms.scan_zero.
  apply (tr_loopZ (fun x : Z * Z => x)). intros [c l]. split; reflexivity.
Qed.

Lemma tr_arm_COPY_ : AMR idu ubsan_halts.Z.InflateArms.arm_COPY_ ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_COPY_.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_COPY_ _) => exact tr_arm_COPY_ : amrdb.

Lemma tr_arm_STORED : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_STORED iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_STORED (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_STORED _ _) _) => apply tr_arm_STORED : amrdb.

Lemma tr_arm_TYPEDO : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_TYPEDO iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPEDO (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_TYPEDO _ _) _) => apply tr_arm_TYPEDO : amrdb.

Lemma tr_arm_TYPE : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_TYPE iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TYPE (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_TYPE _ _) _) => apply tr_arm_TYPE : amrdb.

Lemma tr_arm_DICT : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_DICT iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_DICT (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_DICT _ _) _) => apply tr_arm_DICT : amrdb.

Lemma tr_arm_DICTID : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_DICTID iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_DICTID (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_DICTID _ _) _) => apply tr_arm_DICTID : amrdb.

Lemma tr_arm_HCRC : AMR idu ubsan_halts.Z.InflateArms.arm_HCRC ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_HCRC.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_HCRC _) => exact tr_arm_HCRC : amrdb.

Lemma tr_name_like : forall flag, AMR idb (ubsan_halts.Z.InflateArms.name_like flag)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.name_like flag).
Proof.
  intros flag. unfold ubsan_halts.Z.InflateArms.name_like, ubsan_halts.ZlibSpec.zmodel.InflateArms.name_like.
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros s; trv; cbv beta].
  apply AMR_if; [lf| |amr].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros r; trv; cbv beta].
  apply AMR_if; [lf| amr|].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros w; trv; cbv beta].
  rewrite <- tr_scan_zero_fun. autorewrite with tr. destruct (ubsan_halts.Z.InflateArms.scan_zero _ _ _) as [copy len].
    amr.
Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.name_like _) _) => apply tr_name_like : amrdb.

Lemma tr_arm_COMMENT : AMR idu ubsan_halts.Z.InflateArms.arm_COMMENT
  ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_COMMENT.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_COMMENT _) => exact tr_arm_COMMENT : amrdb.

Lemma tr_arm_NAME : AMR idu ubsan_halts.Z.InflateArms.arm_NAME ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_NAME.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_NAME _) => exact tr_arm_NAME : amrdb.

Lemma tr_arm_EXTRA : AMR idu ubsan_halts.Z.InflateArms.arm_EXTRA ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_EXTRA.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_EXTRA _) => exact tr_arm_EXTRA : amrdb.

Lemma tr_arm_EXLEN : AMR idu ubsan_halts.Z.InflateArms.arm_EXLEN ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_EXLEN.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_EXLEN _) => exact tr_arm_EXLEN : amrdb.

Lemma tr_arm_OS : AMR idu ubsan_halts.Z.InflateArms.arm_OS ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_OS.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_OS _) => exact tr_arm_OS : amrdb.

Lemma tr_arm_TIME : AMR idu ubsan_halts.Z.InflateArms.arm_TIME ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TIME.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_TIME _) => exact tr_arm_TIME : amrdb.

Lemma tr_arm_FLAGS : AMR idu ubsan_halts.Z.InflateArms.arm_FLAGS ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_FLAGS.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.arm_FLAGS _) => exact tr_arm_FLAGS : amrdb.
