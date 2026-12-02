(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IbA_Cl0p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflDec6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InflateInvDec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma ib_testbit_high64 : forall h m, 0 <= h < 2 ^ 64 -> 64 <= m -> Z.testbit h m = false.
Proof.
  intros h m Hh Hm. destruct (Z.eq_dec h 0) as [->|NZ]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 64); [| lia]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
Qed.

Lemma ib_mask_exec : forall h e, 0 <= h < 2 ^ 64 -> 0 <= e < 32 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof.
  intros h e Hh He. rewrite zaluw_sll_m1 by lia.
  replace (2 ^ 64 - 2 ^ e) with (Z.ldiff (Z.ones 64) (Z.ones e)).
  2:{ rewrite <- Z.sub_nocarry_ldiff.
      - unfold Z.ones. rewrite !Z.shiftl_1_l. lia.
      - apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.bits_0.
        destruct (Z_lt_le_dec m e); [| rewrite (Z.ones_spec_high e m) by lia; reflexivity].
        rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. reflexivity. }
  rewrite Z.lxor_m1_r. rewrite <- Z.ldiff_land.
  rewrite <- (Z.land_ones h e) by lia.
  apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.ldiff_spec, Z.land_spec.
  destruct (Z_lt_le_dec m e).
  - rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high e m) by lia. destruct (Z_lt_le_dec m 64).
    + rewrite (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 64 m) by lia. rewrite (ib_testbit_high64 h m) by lia. reflexivity.
Qed.

 
Lemma ib_idx0_probe : forall h n, 0 <= h < 2 ^ 64 -> 0 <= n < 32 ->
  Z.land (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) h = BITSv h n.
Proof. intros h n Hh Hn. rewrite Z.land_comm, ib_mask_exec by lia. rewrite BITSv_mod by lia. reflexivity. Qed.
Lemma ib_idx0_probe' : forall h n, 0 <= h < 2 ^ 64 -> 0 <= n < 32 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) = BITSv h n.
Proof. intros h n Hh Hn. rewrite ib_mask_exec by lia. rewrite BITSv_mod by lia. reflexivity. Qed.
