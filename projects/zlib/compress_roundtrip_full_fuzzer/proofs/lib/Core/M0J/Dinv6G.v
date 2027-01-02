(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.Dinv6G — M0 deflate at every deflateInit2 geometry (              ,           , r1, NEW): the
    between-call invariant [dinv6G], M0J.Dinv6's [dinv6] with no size pin.

    [dinv6] = the kit's [DD] /\ [PATG6] /\ w_size 32768 /\ hash_size 32768 /\ lit_bufsize 16384 /\ the stream in
    range.  Here the three sizes are dropped: the kit's dwf carries the geometry ([dinv6G_geoZ]: windowBits 9..15,
    lit_bufsize = 2 ^ (hash_bits - 1)).  r1 reads the MAIN kit (RefDeflSafeI1.DD, as              ZL2D6/Dp6_pathiG
    does): memLevel 1..4 comes with the in-place dwf widening the    ruled at        s3, with no change to this text.
    [dinvq6G] adds gzio's mode-wise [QZ] (Br_qzd), which reads no size.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeI1 Core.Z.GeoZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_qzd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** what a deflate stream's state keeps between calls, at any wrapper and any deflateInit2 geometry *)
Definition dinv6G (ds : deflate_state) : Prop :=
  DD ds /\ PATG6 ds /\ zstrm_okP (zstrm_of_cs (ds_strm ds)).

Definition dinvq6G (s : deflate_state) : Prop := dinv6G s /\ QZ s.

Lemma dinvq6G_zok : forall x, dinvq6G x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & Z) & _). exact Z. Qed.

Lemma dwf_geoZ : forall s, dwf s -> geoZ s.
Proof.
  intros s D. unfold geoZ.
  split; [exact (df_wbits _ D)|]. split; [exact (df_wsize _ D)|].
  split; [pose proof (df_hbits _ D); lia|]. split; [exact (df_hsize _ D)|].
  exact (df_lbs _ D).
Qed.

Lemma dinv6G_geoZ : forall s, dinv6G s -> geoZ s.
Proof. intros s ((D & _) & _ & _). exact (dwf_geoZ s D). Qed.

Lemma dinv6G_status4 : forall s, dinv6G s ->
  ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE.
Proof. intros s (_ & P & _). exact (pg6_st _ P). Qed.

(** the 15 / 8 invariant is the G invariant (the sizes are dropped) *)
Lemma dinv6_dinv6G : forall s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinv6 s -> dinv6G
  s.
Proof. intros s (D & P & _ & _ & _ & Z). exact (conj D (conj P Z)). Qed.

Lemma dinvq6_dinvq6G : forall s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinvq6 s ->
  dinvq6G s.
Proof. intros s (I & Q). exact (conj (dinv6_dinv6G s I) Q). Qed.
