(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A54_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZF_gz_eof54A : list Z := str "gz_eof rc=%d" ++ [10] ++ [0].

Definition ge54A_line (v : Z) : list Z := s"gz_eof rc=" ++ sdecZ v ++ [10].

Lemma ge54A_line_len : forall v, 1 <= zlength (ge54A_line v) <= 239.
Proof.
  intros v. unfold ge54A_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length v) as L2.
  cbv delta [DslBytes.byte] in L2.
  generalize dependent (sdecZ v). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma ge54A_line_bytes : forall v, Forall (fun ch => 0 <= ch < 256) (ge54A_line v).
Proof.
  intros v. unfold ge54A_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition ge54A_args (v : Z) : list parg := [PA_i v].

Lemma ge54A_renders_args : forall v, -2^31 <= v < 2^31 ->
  renders ZF_gz_eof54A (ge54A_args v) (ge54A_line v).
Proof. intros. unfold ge54A_line, ge54A_args, ZF_gz_eof54A. pp_zline. Qed.

 
Lemma ge54A_fmt_static : (LiteralDataAU.literal_check SA54_FMT (removelast ZF_gz_eof54A) && (last ZF_gz_eof54A 1 =? 0) && Printf_model.pass1_ok ZF_gz_eof54A)%bool = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ge54A_fp_calls_args : forall v, fp_calls (length ZF_gz_eof54A) ZF_gz_eof54A (ge54A_args v) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma arg_i54A : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. unfold A_nsiteS.arg_staticA. split; [exact H|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma ge54A_args_static : forall v (x13 x14 x15 x16 x17 : word), -2^31 <= v < 2^31 ->
  A_nsiteS.args_staticA ([Z_to_bv 64 v; x13; x14; x15; x16; x17] ++ []) (ge54A_args v).
Proof.
  intros v x13 x14 x15 x16 x17 H. cbn [app ge54A_args A_nsiteS.args_staticA].
  split; [apply arg_i54A; exact H| exact I].
Qed.
