(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 d2dbd01d27610a37ac271808473c84b8 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_dkit Core.P.Z_adler32 Core.P.Zg_adler32_iface Asan.P.Zg_adler32_loops.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum
  ubsan_halts.Z.ZChkArith ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel.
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


Definition PC_AZ_SBYTES : Z := 0x1cb9c.
Definition PC_AZ_SCOMB : Z := 0x1cbb4.




Lemma adl_raw_split : forall k d u v,
  adl_raw (bZ d) u v = adl_raw (bZ (skipn k d)) (fst (adl_raw (bZ (firstn k d)) u v)) (snd (adl_raw (bZ (firstn k d)) u v)).
Proof. intros. rewrite <- (firstn_skipn k d) at 1. rewrite bZ_app. apply adl_raw_app'. Qed.

Lemma lor_congr : forall rest a' b' A Bs, a' mod ABASE = A mod ABASE -> b' mod ABASE = Bs mod ABASE ->
  Z.lor ((snd (adl_raw rest a' b') mod ABASE) * 65536) (fst (adl_raw rest a' b') mod ABASE)
  = Z.lor ((snd (adl_raw rest A Bs) mod ABASE) * 65536) (fst (adl_raw rest A Bs) mod ABASE).
Proof.
  intros rest a' b' A Bs E1 E2. destruct (adl_raw_congr rest a' b' A Bs E1 E2) as [C1 C2]. rewrite C1, C2. reflexivity.
Qed.

Definition PC_AZ_MID : Z := 0x1cd88.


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



