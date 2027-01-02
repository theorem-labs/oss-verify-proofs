(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Z.GeoZ — deflateInit2's geometry on an S5 deflate state, for the Z/ layer (              ,           , r0;
      mmap-port names         the same body as W5R/P/Z_drepG.geoG (        ), so exact converts between them;
      Z/ cannot import W5R/P, whose files read the image).

    w_bits 9..15 and hash_bits 8..16 (memLevel 1..9: hash_bits = memLevel + 7), with w_size = 2^w_bits,
    hash_size = 2^hash_bits and lit_bufsize = 2^(hash_bits - 1).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
Local Open Scope Z_scope.

Definition geoZ (s : deflate_state) : Prop :=
  9 <= ds_w_bits s <= 15 /\ ds_w_size s = 2 ^ ds_w_bits s
  /\ 8 <= ds_hash_bits s <= 16 /\ ds_hash_size s = 2 ^ ds_hash_bits s
  /\ ds_lit_bufsize s = 2 ^ (ds_hash_bits s - 1).

Lemma geoZ_ranges : forall s, geoZ s ->
  512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ 128 <= ds_lit_bufsize s <= 32768.
Proof.
  intros s (Wb & Ew & Hb & Eh & El). rewrite Ew, Eh, El.
  assert (P : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b) by (intros a b Hab; apply Z.pow_le_mono_r; lia).
  split; [split; [apply (P 9) | apply (P _ 15)] | split; [split; [apply (P 8) | apply (P _ 16)]
          | split; [apply (P 7) | apply (P _ 15)]]]; lia.
Qed.

(** the 15 / 8 geometry the 15 / 8 files pin (w_bits 15, hash_bits 15) *)
Lemma geoZ_15_15 : forall s, ds_w_bits s = 15 -> ds_hash_bits s = 15 ->
  geoZ s <-> (ds_w_size s = 32768 /\ ds_hash_size s = 32768 /\ ds_lit_bufsize s = 16384).
Proof.
  intros s Wb Hb. unfold geoZ. rewrite Wb, Hb. cbn. split.
  - intros (_ & A & _ & B & C). auto.
  - intros (A & B & C). repeat split; auto; lia.
Qed.
