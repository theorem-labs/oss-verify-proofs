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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A47_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_puts47 : list Z := str "gz_puts n=%lu rc=%d err=%d" ++ [10] ++ [0].

 
Definition ps47_line (n r e : Z) : list Z :=
  s"gz_puts n=" ++ udecZ n ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma ps47_line_len : forall n r e, 1 <= zlength (ps47_line n r e) <= 239.
Proof.
  intros n r e. unfold ps47_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma ps47_line_bytes : forall n r e, Forall (fun ch => 0 <= ch < 256) (ps47_line n r e).
Proof.
  intros n r e. unfold ps47_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Definition ps47_args (n r e : Z) : list parg := [PA_lu n; PA_i r; PA_i e].

Lemma ps47_renders_args : forall n r e, 0 <= n < 2^64 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_puts47 (ps47_args n r e) (ps47_line n r e).
Proof.
  intros n r e HN HR HE. unfold ps47_line, ps47_args, ZF_gz_puts47.
  pp_bounds. eapply renders_intro.
  - pp_fuel. repeat pp_step. reflexivity.
  - pp_concat.
Qed.

Lemma ps47_fmt_static : Pf_iface.fmt_static S47_FMT ZF_gz_puts47 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ps47_fp_calls_args : forall n r e, fp_calls (length ZF_gz_puts47) ZF_gz_puts47 (ps47_args n r e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_47 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i47 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_47.
Qed.
Lemma arg_lu47 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H.
Qed.

Lemma ps47_args_static : forall n r e (x15 x16 x17 : word),
  0 <= n < 2^64 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 n; Z_to_bv 64 r; Z_to_bv 64 e; x15; x16; x17] ++ []) (ps47_args n r e).
Proof.
  intros n r e x15 x16 x17 H1 H2 H3. cbn [app ps47_args Pf_iface.args_static].
  split; [apply arg_lu47; exact H1|]. split; [apply arg_i47; exact H2|].
  split; [apply arg_i47; exact H3| exact I].
Qed.
