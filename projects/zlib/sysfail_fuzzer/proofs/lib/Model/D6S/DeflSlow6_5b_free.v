(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_5b_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_5.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6 DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_5_free. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma lxor_m1 : forall a, Z.lxor a (-1) = - a - 1.
Proof. intros a. rewrite Z.lxor_m1_r. unfold Z.lnot. lia. Qed.
Lemma mod_pow2_le : forall x j k, 0 <= j <= k -> (x mod 2 ^ k) mod 2 ^ j = x mod 2 ^ j.
Proof.
  intros x j k Hjk. replace (2 ^ k) with (2 ^ j * 2 ^ (k - j)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.
Lemma szwrap32_shift : forall b, exists q, szwrap 32 b = b + q * 2 ^ 32.
Proof.
  intros b. unfold szwrap. exists (- ((b + 2 ^ (32 - 1)) / 2 ^ 32)).
  pose proof (Z.div_mod (b + 2 ^ (32 - 1)) (2 ^ 32) ltac:(lia)). lia.
Qed.
Lemma shr8_mod8 : forall x, (x / 2 ^ 8) mod 2 ^ 8 = (x mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros x. rewrite (Z.div_mod x (2 ^ 16)) at 1 by lia.
  replace (2 ^ 16 * (x / 2 ^ 16) + x mod 2 ^ 16) with (x mod 2 ^ 16 + (x / 2 ^ 16 * 2 ^ 8) * 2 ^ 8) by lia.
  rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound x (2 ^ 16) ltac:(lia)). split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.
Lemma tdist_D : forall a b,
  (a + Z.lxor (szwrap 32 b) (-1) + -1) mod 2 ^ 16 = (a - b + -2) mod 2 ^ 16.
Proof.
  intros a b. rewrite lxor_m1. destruct (szwrap32_shift b) as [q Eq]. rewrite Eq.
  replace (a + (- (b + q * 2 ^ 32) - 1) + -1) with ((a - b + -2) + (- q * 2 ^ 16) * 2 ^ 16) by lia.
  apply Z.mod_add. lia.
Qed.
End FXG.
