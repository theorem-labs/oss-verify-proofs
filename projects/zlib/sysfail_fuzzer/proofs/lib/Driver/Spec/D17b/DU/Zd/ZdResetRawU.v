(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land_neg64 : forall w, -2^63 <= w < 0 -> Z.land w 18446744073709551615 = w + 2^64.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. Z.div_mod_to_equations. lia. Qed.

Lemma lit_neq : forall z c, -2^63 <= z < 2^63 -> 0 <= c < 2^63 -> z <> c -> Z_to_bv 64 z <> Z_to_bv 64 c.
Proof.
  intros z c Hz Hc Hne E. apply (f_equal (@bv_unsigned 64)) in E. rewrite !Z_to_bv_unsigned in E.
  unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia.
Qed.
