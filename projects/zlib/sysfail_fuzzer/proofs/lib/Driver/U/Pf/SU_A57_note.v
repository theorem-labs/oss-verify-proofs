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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A57_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_error57 : list Z := str "gz_error err=%d" ++ [10] ++ [0].

 
Definition ge57_line (e : Z) : list Z := s"gz_error err=" ++ sdecZ e ++ [10].

Lemma ge57_line_len : forall e, 1 <= zlength (ge57_line e) <= 239.
Proof.
  intros e. unfold ge57_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length e) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma ge57_line_bytes : forall e, Forall (fun ch => 0 <= ch < 256) (ge57_line e).
Proof.
  intros e. unfold ge57_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ge57_renders : forall e, -2^31 <= e < 2^31 -> renders ZF_gz_error57 [PA_i e] (ge57_line e).
Proof. intros. unfold ge57_line, ZF_gz_error57. pp_zline. Qed.

Lemma ge57_fmt_static : Pf_iface.fmt_static S57_FMT ZF_gz_error57 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ge57_fp_calls : forall e, fp_calls (length ZF_gz_error57) ZF_gz_error57 [PA_i e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_57n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

 
Lemma ge57_args_static : forall e (x13 x14 x15 x16 x17 : word), -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 e; x13; x14; x15; x16; x17] ++ []) [PA_i e].
Proof.
  intros e x13 x14 x15 x16 x17 H. cbn [app Pf_iface.args_static Pf_iface.arg_static].
  split; [| exact I]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_57n.
Qed.

 
Lemma ge57_what_static : Pf_iface.str_static S57_WHAT (s"  msg") = true.
Proof. vm_compute. reflexivity. Qed.
