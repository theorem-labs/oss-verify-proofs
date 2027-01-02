(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * A.RT_bytes8 — F1 (              ,           ): any 8 bytes are the little-endian image of a word, so a
    present, writable 8-byte cell holds SOME C8 value. Under F1 the fake stack's hint word is a ghost (R_fs_defs.fs_hint
    is an existential over the C8 value), and the laws that let it change arbitrarily need this. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem.
Import ListNotations.
Open Scope Z_scope.

Lemma bytes_le_cons : forall (b : byte) rest,
  bytes_le_to_Z (b :: rest) = bv_unsigned b + 256 * bytes_le_to_Z rest.
Proof.
  intros b rest. cbn [bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- Z.add_nocarry_lor; [lia|].
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i 8) as [Lt|Ge].
  - change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
  - assert (Hb : Z.testbit (bv_unsigned b) i = false).
    { destruct (Z.eq_dec (bv_unsigned b) 0) as [E|E]; [rewrite E; apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; [lia|]. apply Z.lt_le_trans with (2 ^ 8); [lia|].
      apply Z.pow_le_mono_r; lia. }
    rewrite Hb. reflexivity.
Qed.

Lemma bytes_le_range : forall bs, 0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  induction bs as [|b rest IH]; [cbn; lia|].
  rewrite bytes_le_cons. pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
  cbn [length]. rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat (length rest))) with (8 + 8 * Z.of_nat (length rest)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma le_bytes_roundtrip : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b rest IH]; [reflexivity|].
  cbn [length Z_to_le_bytes]. rewrite bytes_le_cons.
  pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
  pose proof (bytes_le_range rest) as Rr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap8_mod. change (2 ^ 8) with 256.
    rewrite (Z.mul_comm 256), Z.mod_add by lia. apply Z.mod_small; lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z rest) with (bv_unsigned b + bytes_le_to_Z rest * 256) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. rewrite Z.add_0_l. exact IH.
Qed.

(** every 8 bytes are some word's little-endian image *)
Lemma le8_of_bytes : forall bs, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. pose proof (bytes_le_range bs) as R. rewrite L in R. cbn in R.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N]. rewrite Z.mod_small by lia.
  rewrite <- L at 1. exact (le_bytes_roundtrip bs).
Qed.
