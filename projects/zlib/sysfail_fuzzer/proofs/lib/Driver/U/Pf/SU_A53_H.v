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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqArmLibP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A53_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_offset53 : list Z := str "gz_offset rc=%lld err=%d" ++ [10] ++ [0].

 
Definition off53_line (v e : Z) : list Z := s"gz_offset rc=" ++ sdecZ v ++ s" err=" ++ sdecZ e ++ [10].

Lemma off53_line_len : forall v e, 1 <= zlength (off53_line v e) <= 239.
Proof.
  intros v e. unfold off53_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length v) as L1. pose proof (PA_model.sdecZ_length e) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ v). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma off53_line_bytes : forall v e, Forall (fun ch => 0 <= ch < 256) (off53_line v e).
Proof.
  intros v e. unfold off53_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition off53_args (v e : Z) : list parg := [PA_li v; PA_i e].

Lemma off53_renders_args : forall v e, -2^63 <= v < 2^63 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_offset53 (off53_args v e) (off53_line v e).
Proof. intros. unfold off53_line, ZF_gz_offset53, off53_args. GzqArmLibP.pp_lineG. Qed.

Lemma off53_fmt_static : Pf_iface.fmt_static S53U_FMT ZF_gz_offset53 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma off53_fp_calls_args : forall v e, fp_calls (length ZF_gz_offset53) ZF_gz_offset53 (off53_args v e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_53 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

 
Lemma off53_args_static : forall v e (x14 x15 x16 x17 : word),
  -2^63 <= v < 2^63 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 v; Z_to_bv 64 e; x14; x15; x16; x17] ++ []) (off53_args v e).
Proof.
  intros v e x14 x15 x16 x17 H1 H2. cbn [app off53_args Pf_iface.args_static Pf_iface.arg_static].
  split; [split; [exact H1| rewrite Z_to_bv_unsigned; reflexivity]|].
  split; [| exact I]. split; [exact H2|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_53.
Qed.
