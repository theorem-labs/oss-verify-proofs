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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A35_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_open35 : list Z := str "gz_open mode=%s plen=%lu ok=%d fds=%d" ++ [10] ++ [0].

 
Definition go35_line (mode : list Z) (plen ok nfds : Z) : list Z :=
  s"gz_open mode=" ++ mode ++ s" plen=" ++ udecZ plen ++ s" ok=" ++ sdecZ ok ++ s" fds=" ++ sdecZ nfds ++ [10].

Lemma go35_line_len : forall mode plen ok nfds, zlength mode <= 100 -> 1 <= zlength (go35_line mode plen ok nfds) <= 239.
Proof.
  intros mode plen ok nfds LM. unfold go35_line, zlength in *. cbv delta [DslBytes.byte] in *.
  pose proof (PA_model.udecZ_length plen) as L1. pose proof (PA_model.sdecZ_length ok) as L2.
  pose proof (PA_model.sdecZ_length nfds) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ plen). generalize dependent (sdecZ ok). generalize dependent (sdecZ nfds). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma go35_line_bytes : forall mode plen ok nfds, Forall (fun ch => 0 <= ch < 256) mode ->
  Forall (fun ch => 0 <= ch < 256) (go35_line mode plen ok nfds).
Proof.
  intros mode plen ok nfds BM. unfold go35_line.
  repeat first [exact BM| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Definition go35_args (mode : list Z) (plen ok nfds : Z) : list parg :=
  [PA_s mode; PA_lu plen; PA_i ok; PA_i nfds].

Lemma go35_renders_args : forall mode plen ok nfds, 0 <= plen < 2^64 -> -2^31 <= ok < 2^31 -> -2^31 <= nfds < 2^31 ->
  zlength mode <= 100 ->
  renders ZF_gz_open35 (go35_args mode plen ok nfds) (go35_line mode plen ok nfds).
Proof.
  intros mode plen ok nfds HP HO HN HL. unfold go35_line, go35_args, ZF_gz_open35.
  pose proof (zlength_nonneg' mode).
  pp_bounds. eapply renders_intro.
  - pp_fuel. repeat pp_step. reflexivity.
  - pp_concat.
Qed.

Lemma go35_fmt_static : Pf_iface.fmt_static S35_FMT ZF_gz_open35 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma go35_fp_calls_args : forall mode plen ok nfds,
  fp_calls (length ZF_gz_open35) ZF_gz_open35 (go35_args mode plen ok nfds) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_35n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i35 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_35n.
Qed.
Lemma arg_lu35 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H.
Qed.
