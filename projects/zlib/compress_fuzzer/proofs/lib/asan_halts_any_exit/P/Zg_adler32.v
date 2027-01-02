
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 8 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_dkit Z_adler32 Zg_adler32_iface Zg_adler32_loops.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma wz_add_neg : forall x k, wz (x + (18446744073709551616 - k)) = wz (x - k).
Proof.
  intros x k. apply Z_to_bv_eqm. replace (x + (18446744073709551616 - k)) with ((x - k) + 1 * 18446744073709551616) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Definition NB : nat := 347 * 16.

Definition PC_AZ_SBYTES : Z := 0x1a154.
Definition PC_AZ_SCOMB : Z := 0x1a16c.

Lemma adl_raw_split : forall k d u v,
  adl_raw (bZ d) u v = adl_raw (bZ (skipn k d)) (fst (adl_raw (bZ (firstn k d)) u v)) (snd (adl_raw (bZ (firstn k d)) u v)).
Proof. intros. rewrite <- (firstn_skipn k d) at 1. rewrite bZ_app. apply adl_raw_app'. Qed.

Lemma lor_congr : forall rest a' b' A Bs, a' mod ABASE = A mod ABASE -> b' mod ABASE = Bs mod ABASE ->
  Z.lor ((snd (adl_raw rest a' b') mod ABASE) * 65536) (fst (adl_raw rest a' b') mod ABASE)
  = Z.lor ((snd (adl_raw rest A Bs) mod ABASE) * 65536) (fst (adl_raw rest A Bs) mod ABASE).
Proof.
  intros rest a' b' A Bs E1 E2. destruct (adl_raw_congr rest a' b' A Bs E1 E2) as [C1 C2]. rewrite C1, C2. reflexivity.
Qed.

Definition PC_AZ_MID : Z := 0x1a340.

Lemma len1_spec_eq : forall adler B (c : byte), adler32_z_spec adler B [c] = DeflateLz.adler32_len1 adler (bv_unsigned c).
Proof. intros. reflexivity. Qed.

Lemma spec_gen : forall adler B d, Z.of_nat (length d) <> 1 -> B <> 0 ->
  adler32_z_spec adler B d
  = Z.lor ((snd (adl_raw (bZ d) (adler mod 65536) (adler mod 2 ^ 32 / 2 ^ 16)) mod ABASE) * 2 ^ 16)
          (fst (adl_raw (bZ d) (adler mod 65536) (adler mod 2 ^ 32 / 2 ^ 16)) mod ABASE).
Proof.
  intros adler B d H1 H2. unfold adler32_z_spec, lo16, hi16. change (2 ^ 16) with 65536 at 1.
  replace (Z.of_nat (length d) =? 1) with false by (symmetry; apply Z.eqb_neq; exact H1).
  replace (B =? 0) with false by (symmetry; apply Z.eqb_neq; exact H2).
  destruct (adl_raw _ _ _); reflexivity.
Qed.
