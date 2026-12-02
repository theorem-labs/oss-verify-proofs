(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate H_fill to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_lenF.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma xs_eq : forall x, 0 <= x < 2^64 ->
  Z.lxor (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x))
  = xorshift_next x.
Proof.
  intros x Hx. unfold xorshift_next, shr64, shl64. rewrite m64_mod. unfold two64.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x).
  set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.shiftl x1 25 mod 18446744073709551616) x1).
  set (x2 := Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616)).
  apply Z.lxor_comm.
Qed.

Local Lemma lxor_range64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof. intros a b Ha Hb. apply Z_lxor_range; assumption. Qed.

Lemma xorshift_next_range : forall x, 0 <= x < 2^64 -> 0 <= xorshift_next x < 2^64.
Proof.
  intros x Hx. unfold xorshift_next, shr64, shl64. rewrite m64_mod. unfold two64.
  assert (R1 : 0 <= Z.lxor x (Z.shiftr x 12) < 2^64).
  { apply lxor_range64; [lia|]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  set (x1 := Z.lxor x (Z.shiftr x 12)) in *.
  assert (R2 : 0 <= Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616) < 2^64).
  { apply lxor_range64; [lia|]. pose proof (Z.mod_pos_bound (Z.shiftl x1 25) 18446744073709551616 ltac:(lia)). lia. }
  set (x2 := Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616)) in *.
  apply lxor_range64; [lia|]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Local Lemma fill_byte_eq : forall x, 0 <= x ->
  (Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24) mod 256 = fill_byte x.
Proof.
  intros x Hx. unfold fill_byte, rand_mult_lo. rewrite !m32_mod. unfold two32.
  change 1332534557 with 0x4F6CDD1D. set (M := 0x4F6CDD1D).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia. change 256 with (2^8). change 18446744073709551616 with (2^64). change 4294967296 with (2^32).
  apply Z.bits_inj'. intros k Hk.
  destruct (Z_lt_dec k 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia.
    rewrite !Z.mod_pow2_bits_low by lia.
    replace (Z.testbit (x mod 2 ^ 32 * M) (k + 24)) with (Z.testbit ((x mod 2 ^ 32 * M) mod 2^32) (k + 24)) by (rewrite Z.mod_pow2_bits_low by lia; reflexivity).
    replace (Z.testbit (x * M) (k + 24)) with (Z.testbit ((x * M) mod 2^32) (k + 24)) by (rewrite Z.mod_pow2_bits_low by lia; reflexivity).
    rewrite <- (Z.mul_mod_idemp_l x M (2^32)) by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Fixpoint fb_list (k : nat) (x : Z) : list Z :=
  match k with O => [] | S k' => fill_byte (xorshift_next x) :: fb_list k' (xorshift_next x) end.

Fixpoint fb_last (k : nat) (x : Z) : Z :=
  match k with O => x | S k' => fb_last k' (xorshift_next x) end.

Local Lemma Z_to_bv8_mod : forall e, Z_to_bv 8 (e mod 256) = Z_to_bv 8 e.
Proof. intros e. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_mod by lia. reflexivity. Qed.

Lemma le1_fill : forall x, 0 <= x ->
  le1 (Z_to_bv 64 (Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24)) = [Z_to_bv 8 (fill_byte x)].
Proof.
  intros x Hx. unfold le1. cbn [Z_to_le_bytes].
  assert (R : 0 <= Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24 < 2^64).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mod_pos_bound (x * 1332534557) 18446744073709551616 ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite unsigned_lit by exact R. rewrite <- Z_to_bv8_mod, fill_byte_eq by lia. reflexivity.
Qed.

Lemma upd_at_app : forall {A} (done : list A) x rest b, upd (done ++ x :: rest) (length done) b = done ++ b :: rest.
Proof. induction done as [|y done IH]; intros x rest b; cbn [app length upd]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Definition fillW (vA Q n : Z) : list (Z * Z) := [(vA + 168, vA + 176); (Q, Q + n)].
