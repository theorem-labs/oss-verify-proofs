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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A56_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_clearerr56 : list Z := str "gz_clearerr err=%d eof=%d" ++ [10] ++ [0].

 
Definition clr56_line (e v : Z) : list Z := s"gz_clearerr err=" ++ sdecZ e ++ s" eof=" ++ sdecZ v ++ [10].

Lemma clr56_line_len : forall e v, 1 <= zlength (clr56_line e v) <= 239.
Proof.
  intros e v. unfold clr56_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length e) as L1. pose proof (PA_model.sdecZ_length v) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ e). generalize dependent (sdecZ v). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma clr56_line_bytes : forall e v, Forall (fun ch => 0 <= ch < 256) (clr56_line e v).
Proof.
  intros e v. unfold clr56_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma clr56_renders : forall e v, -2^31 <= e < 2^31 -> -2^31 <= v < 2^31 ->
  renders ZF_gz_clearerr56 [PA_i e; PA_i v] (clr56_line e v).
Proof. intros. unfold clr56_line, ZF_gz_clearerr56. pp_zline. Qed.

Lemma clr56_fmt_static : Pf_iface.fmt_static SU_FMT_GZ_CLEARERR ZF_gz_clearerr56 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma clr56_fp_calls : forall e v, fp_calls (length ZF_gz_clearerr56) ZF_gz_clearerr56 [PA_i e; PA_i v] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_56n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i56 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_56n.
Qed.

 
Definition clr56_args (e v : Z) : list parg := [PA_i e; PA_i v].
Lemma clr56_args_static : forall e v (x14 x15 x16 x17 : word), -2^31 <= e < 2^31 -> -2^31 <= v < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 e; Z_to_bv 64 v; x14; x15; x16; x17] ++ []) (clr56_args e v).
Proof.
  intros e v x14 x15 x16 x17 H1 H2. cbn [app clr56_args Pf_iface.args_static].
  split; [apply arg_i56; exact H1|]. split; [apply arg_i56; exact H2| exact I].
Qed.
Lemma clr56_renders_args : forall e v, -2^31 <= e < 2^31 -> -2^31 <= v < 2^31 ->
  renders ZF_gz_clearerr56 (clr56_args e v) (clr56_line e v).
Proof. intros. unfold clr56_args. apply clr56_renders; assumption. Qed.
Lemma clr56_fp_calls_args : forall e v, fp_calls (length ZF_gz_clearerr56) ZF_gz_clearerr56 (clr56_args e v) = [].
Proof. intros. unfold clr56_args. apply clr56_fp_calls. Qed.
