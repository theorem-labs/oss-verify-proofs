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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A36_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_dopen36 : list Z := str "gz_dopen src=%u fd=%d mode=%s ok=%d" ++ [10] ++ [0].

 
Definition gd36_line (src : N) (fd : Z) (mode : list Z) (ok : Z) : list Z :=
  s"gz_dopen src=" ++ udecN src ++ s" fd=" ++ sdecZ fd ++ s" mode=" ++ mode ++ s" ok=" ++ sdecZ ok ++ [10].

Lemma gd36_line_len : forall src fd mode ok, zlength mode <= 100 -> 1 <= zlength (gd36_line src fd mode ok) <= 239.
Proof.
  intros src fd mode ok LM. unfold gd36_line, zlength in *. cbv delta [DslBytes.byte] in *.
  pose proof (PA_model.udecZ_length (Z.of_N src)) as L1. pose proof (PA_model.sdecZ_length fd) as L2.
  pose proof (PA_model.sdecZ_length ok) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  change (udecN src) with (udecZ (Z.of_N src)).
  generalize dependent (udecZ (Z.of_N src)). generalize dependent (sdecZ fd). generalize dependent (sdecZ ok). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gd36_line_bytes : forall src fd mode ok, Forall (fun ch => 0 <= ch < 256) mode ->
  Forall (fun ch => 0 <= ch < 256) (gd36_line src fd mode ok).
Proof.
  intros src fd mode ok BM. unfold gd36_line. change (udecN src) with (udecZ (Z.of_N src)).
  repeat first [exact BM| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Definition gd36_args (src : N) (fd : Z) (mode : list Z) (ok : Z) : list parg :=
  [PA_u (Z.of_N src); PA_i fd; PA_s mode; PA_i ok].

Lemma gd36_renders_args : forall src fd mode ok, (src < 4)%N -> -2^31 <= fd < 2^31 -> -2^31 <= ok < 2^31 ->
  zlength mode <= 100 ->
  renders ZF_gz_dopen36 (gd36_args src fd mode ok) (gd36_line src fd mode ok).
Proof.
  intros src fd mode ok HS HF HO HL. unfold gd36_line, gd36_args, ZF_gz_dopen36. change (udecN src) with (udecZ (Z.of_N src)).
  assert (HS' : 0 <= Z.of_N src < 2^32) by lia. pose proof (zlength_nonneg' mode).
  pp_bounds. eapply renders_intro.
  - pp_fuel. repeat pp_step. reflexivity.
  - pp_concat.
Qed.

Lemma gd36_fmt_static : Pf_iface.fmt_static S36_FMT ZF_gz_dopen36 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gd36_fp_calls_args : forall src fd mode ok,
  fp_calls (length ZF_gz_dopen36) ZF_gz_dopen36 (gd36_args src fd mode ok) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_36n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i36 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_36n.
Qed.
Lemma arg_u36 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_36n. apply Z.mod_small. exact H.
Qed.
