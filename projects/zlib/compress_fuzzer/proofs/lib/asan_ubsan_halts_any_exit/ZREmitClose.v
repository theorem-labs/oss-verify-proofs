(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk ZBitsOut BwStream Deflate Trees CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro ZRTreeState ZREvSnap SwEv ZRThread ZREmitBody ZREmitFace ZRGzFace
  ZReproG6Q Gap7Strict.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem zr_staleseam_holds : ZR_StaleSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEvs & _).
  eapply Forall_impl; [|exact HEvs].
  intros ev HE.
  destruct HE as ((_ & Hblf & _) & _).
  unfold ZR_BlfAll.
  intros i Hi.
  apply Hblf. unfold BL_CODES. exact Hi.
Qed.

Theorem zr_gzstaleseam_holds : ZR_GzStaleSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEvs & _).
  eapply Forall_impl; [|exact HEvs].
  intros ev HE.
  destruct HE as ((_ & Hblf & _) & _).
  unfold ZR_BlfAll.
  intros i Hi.
  apply Hblf. unfold BL_CODES. exact Hi.
Qed.

Theorem ZRepro_Emitter_default_zlib_holds : ZRepro_Emitter_default_zlib.
Proof.
  exact (emitter_face_modulo3 zr_boundseam_holds zr_spanseam_holds
           zr_staleseam_holds).
Qed.

Theorem ZRepro_Emitter_l9_gzip_holds : ZRepro_Emitter_l9_gzip.
Proof.
  exact (emitter_face_gz_modulo3 zr_gzboundseam_holds zr_gzspanseam_holds
           zr_gzstaleseam_holds).
Qed.

Print Assumptions ZRepro_Emitter_default_zlib_holds.
Print Assumptions ZRepro_Emitter_l9_gzip_holds.

Theorem ZR_BodyValidZlib_holds : ZR_BodyValidZlib.
Proof.
  exact (bodyvalid_modulo3 zr_boundseam_holds zr_spanseam_holds
           zr_staleseam_holds).
Qed.

Theorem ZR_BodyValidGzip_holds : ZR_BodyValidGzip.
Proof.
  exact (gz_bodyvalid_modulo3 zr_gzboundseam_holds zr_gzspanseam_holds
           zr_gzstaleseam_holds).
Qed.

Print Assumptions ZR_BodyValidZlib_holds.
Print Assumptions ZR_BodyValidGzip_holds.

(** GAP7 strict decode: MACHINE-accept success on the emitted bodies,
    modulo two statements (the characterization bridge and
    the ENOUGH residue) — the seams are the zero-premise ones. *)
Theorem ZR_BodyStrictZlib_of :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT -> ZR_BodyStrictZlib.
Proof.
  intros HBK EFR.
  exact (bodystrict_modulo3 HBK EFR zr_boundseam_holds zr_spanseam_holds
           zr_staleseam_holds).
Qed.

Theorem ZR_BodyStrictGzip_of :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT -> ZR_BodyStrictGzip.
Proof.
  intros HBK EFR.
  exact (gz_bodystrict_modulo3 HBK EFR zr_gzboundseam_holds
           zr_gzspanseam_holds zr_gzstaleseam_holds).
Qed.

Print Assumptions ZR_BodyStrictZlib_of.
Print Assumptions ZR_BodyStrictGzip_of.
