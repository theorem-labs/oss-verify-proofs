(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A52_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma tl52A_fmt_static : (LiteralDataAU.literal_check SA52_FMT (removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU) && (last OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU 1 =? 0) && Printf_model.pass1_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU)%bool = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tl52A_fp_calls_args : forall v,
  fp_calls (length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU [PA_li v] = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma arg_li52A : forall i, -2^63 <= i < 2^63 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_li i).
Proof.
  intros i H. unfold A_nsiteS.arg_staticA. split; [exact H|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64. reflexivity.
Qed.

Lemma tl52A_args_static : forall v (x13 x14 x15 x16 x17 : word), -2^63 <= v < 2^63 ->
  A_nsiteS.args_staticA ([Z_to_bv 64 v; x13; x14; x15; x16; x17] ++ []) [PA_li v].
Proof.
  intros v x13 x14 x15 x16 x17 H. cbn [app A_nsiteS.args_staticA].
  split; [apply arg_li52A; exact H| exact I].
Qed.
