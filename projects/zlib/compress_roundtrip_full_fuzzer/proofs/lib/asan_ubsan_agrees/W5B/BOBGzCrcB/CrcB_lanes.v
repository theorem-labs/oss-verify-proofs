(* w5b-carry P4 (          ): W5B/BOBGzCrcB/CrcB_lanes.v from live:BOBGzCrcB/CrcB_lanes.v, source md5                                  *)
(** * GzCrcB.CrcB_lanes: low-32-bit arithmetic for crc32_z's braided lanes (gzio P2a)

    The braid loop keeps each lane and word in a 64-bit register whose upper half is junk (lw sign-extends; the
    first lane is zero-extended).  Only bits 0..31 reach a table index or the next lane, so the walk tracks each
    register modulo 2^32.  These lemmas move the index extractions and the lane xors to the model's terms. *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1.cks.CkTables.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1.cks.CkModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1.cks.CkMathCrc.
Import ListNotations.
Open Scope Z_scope.

Module CT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1.cks.CkTables.
Module CM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1.cks.CkModel.

Lemma testbit_small_high : forall x k n, 0 <= x < 2 ^ k -> 0 <= k <= n -> Z.testbit x n = false.
Proof.
  intros x k n Hx Hk. rewrite <- (Z.mod_small x (2 ^ k)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma lxor_mod32 : forall a b, Z.lxor a b mod 2^32 = Z.lxor (a mod 2^32) (b mod 2^32).
Proof.
  intros a b. apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_low, Z.lxor_spec by lia. reflexivity.
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** an index extraction (shift right s, mask M below 2^(32-s)) reads only bits below 32 *)
Lemma land_shiftr_mod32 : forall X s M, 0 <= s <= 32 -> 0 <= M < 2 ^ (32 - s) ->
  Z.land (Z.shiftr X s) M = Z.land (Z.shiftr (X mod 2^32) s) M.
Proof.
  intros X s M Hs HM. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n (32 - s)) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M (32 - s) n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma land_mod32 : forall X M, 0 <= M < 2 ^ 32 -> Z.land X M = Z.land (X mod 2^32) M.
Proof.
  intros X M HM. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M 32 n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

(** the walk's byte-k index, times 4 (srli 6 / 14; andi 1020) *)
Lemma idx_shift : forall x s, 0 <= s ->
  Z.land (Z.shiftr x s) 1020 = 4 * Z.land (Z.shiftr x (s + 2)) 255.
Proof.
  intros x s Hs.
  replace (4 * Z.land (Z.shiftr x (s + 2)) 255) with (Z.shiftl (Z.land (Z.shiftr x (s + 2)) 255) 2)
    by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n 2) as [H|H].
  - rewrite Z.shiftl_spec_low by lia.
    assert (E : Z.testbit 1020 n = false)
      by (destruct (Z.eq_dec n 0) as [->|]; [reflexivity| assert (n = 1) by lia; subst; reflexivity]).
    rewrite E. apply andb_false_r.
  - rewrite Z.shiftl_spec by lia. rewrite Z.land_spec, Z.shiftr_spec by lia.
    replace (n - 2 + (s + 2)) with (n + s) by lia. f_equal.
    change 1020 with (Z.shiftl 255 2). rewrite Z.shiftl_spec by lia. reflexivity.
Qed.

(** a lane's bits 0..31 after xors of table entries kept as any 64-bit values with the right low half *)
Lemma lxor4_mod32 : forall a b c d A B C D,
  A mod 2^32 = a -> B mod 2^32 = b -> C mod 2^32 = c -> D mod 2^32 = d ->
  Z.lxor (Z.lxor (Z.lxor A B) C) D mod 2^32 = Z.lxor (Z.lxor (Z.lxor a b) c) d.
Proof. intros. rewrite !lxor_mod32. subst. reflexivity. Qed.
