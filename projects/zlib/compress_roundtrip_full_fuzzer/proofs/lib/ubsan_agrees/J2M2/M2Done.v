(** * J2M2.M2Done — M2's keep, closed (J2-M2, RT side;             ,           )

    M2Keep's two premises are        's M2Close (asked       , proved       ): [m2_trailer_fin] is [M2TrailerFin]
    as stated, and [keep_closing2] (closing, fin and dead) gives [KeepClosing2].  So [m2_keep_ok : M2_keep].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Fin ubsan_agrees.J2M2.M2Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2Close.
Local Open Scope Z_scope.

Theorem m2_trailer_fin_ok : M2TrailerFin.
Proof. exact (conj M2Close.m2_trailer_fin M2Close.m2_closing_raw_fin). Qed.

Theorem keep_closing2_ok : KeepClosing2.
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hc (Hex & Hao & Hfl) Hd.
  exact (M2Close.keep_closing2 wbits t fed extra ao flush c t1 Hw (or_introl Hc) Hex Hao Hfl Hd).
Qed.

Theorem m2_keep_ok : M2_keep.
Proof. exact (m2_keep m2_trailer_fin_ok keep_closing2_ok). Qed.
