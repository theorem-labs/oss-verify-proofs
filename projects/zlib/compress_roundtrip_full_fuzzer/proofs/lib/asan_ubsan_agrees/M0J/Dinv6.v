(** * M0J.Dinv6 — M0 deflate (              ,           , NEW): the between-call invariant [dinv6] at EVERY wrapper.

    [M0J.DinvW.dinvw] (zlib only:             's [ZL2D3.Dp4_pat.PATG4w]) with D6's pattern
    [ZL2D6.Dp6_pat.PATG6] (raw, zlib and gzip; -1 / -2 after the trailer) in its place, every other conjunct in the
    same position: the kit's [DD], the sizes deflateInit2_(level, 8, windowBits, 8, strategy) gives at 15 / 8, and the
    stream's own fields in range.  [dinvq6] adds gzio's mode-wise [QZ] (Br_qzd), which reads no wrapper.
    [dinvw_dinv6]: every zlib state of DJRw is a [dinv6] state. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflateRel RefDeflSafeLF RefDeflSafeI1 BoundFw DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDA Require Import Br_qzd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D3.Dp4_pat.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_pat.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DinvW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** what a deflate stream's state keeps between calls, at any wrapper *)
Definition dinv6 (ds : deflate_state) : Prop :=
  DD ds /\ PATG6 ds /\ ds_w_size ds = 32768 /\ ds_hash_size ds = 32768 /\ ds_lit_bufsize ds = 16384
  /\ zstrm_okP (zstrm_of_cs (ds_strm ds)).

Definition dinvq6 (s : deflate_state) : Prop := dinv6 s /\ QZ s.

Lemma dinvq6_zok : forall x, dinvq6 x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & _ & _ & _ & Z) & _). exact Z. Qed.

Lemma dinvw_dinv6 : forall x, M0J.DinvW.dinvw x -> dinv6 x.
Proof.
  intros x (D & P & W & H & L & Z).
  split; [exact D|]. split; [exact (PATG6_of_PATG4w x P)|].
  split; [exact W|]. split; [exact H|]. split; [exact L| exact Z].
Qed.

Lemma dinvqw_dinvq6 : forall x, M0J.DinvW.dinvqw x -> dinvq6 x.
Proof. intros x [I Q]. exact (conj (dinvw_dinv6 x I) Q). Qed.
