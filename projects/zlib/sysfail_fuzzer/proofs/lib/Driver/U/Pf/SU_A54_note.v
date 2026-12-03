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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A54_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_eof54 : list Z := str "gz_eof rc=%d" ++ [10] ++ [0].

 
Definition eof54_line (v : Z) : list Z := s"gz_eof rc=" ++ sdecZ v ++ [10].

Lemma eof54_line_len : forall v, 1 <= zlength (eof54_line v) <= 239.
Proof.
  intros v. unfold eof54_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length v) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ v). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma eof54_line_bytes : forall v, Forall (fun ch => 0 <= ch < 256) (eof54_line v).
Proof.
  intros v. unfold eof54_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition eof54_args (v : Z) : list parg := [PA_i v].

Lemma eof54_renders_args : forall v, -2^31 <= v < 2^31 -> renders ZF_gz_eof54 (eof54_args v) (eof54_line v).
Proof. intros v R. unfold eof54_args, eof54_line, ZF_gz_eof54. first [pp_zline | pp_line]. Qed.

Lemma eof54_fmt_static : Pf_iface.fmt_static U54_FMT ZF_gz_eof54 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma eof54_fp_calls_args : forall v, fp_calls (length ZF_gz_eof54) ZF_gz_eof54 (eof54_args v) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_54 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

 
Lemma eof54_args_static : forall v (x13 x14 x15 x16 x17 : word), -2^31 <= v < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 v; x13; x14; x15; x16; x17] ++ []) (eof54_args v).
Proof.
  intros v x13 x14 x15 x16 x17 R. cbn [app eof54_args Pf_iface.args_static].
  split; [| exact I]. cbn [Pf_iface.arg_static]. split; [exact R|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_54.
Qed.
