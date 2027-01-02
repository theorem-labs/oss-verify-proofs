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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A37_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_buffer37 : list Z := str "gz_buffer size=%u rc=%d err=%d" ++ [10] ++ [0].

 
Definition gb37_line (sz r e : Z) : list Z :=
  s"gz_buffer size=" ++ udecZ sz ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma gb37_line_len : forall sz r e, 1 <= zlength (gb37_line sz r e) <= 239.
Proof.
  intros sz r e. unfold gb37_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length sz) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ sz). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gb37_line_bytes : forall sz r e, Forall (fun ch => 0 <= ch < 256) (gb37_line sz r e).
Proof.
  intros sz r e. unfold gb37_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma gb37_renders : forall sz r e, 0 <= sz < 2^32 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_buffer37 [PA_u sz; PA_i r; PA_i e] (gb37_line sz r e).
Proof. intros. unfold gb37_line, ZF_gz_buffer37. pp_zline. Qed.

Lemma gb37_fmt_static : Pf_iface.fmt_static S37_FMT ZF_gz_buffer37 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gb37_fp_calls : forall sz r e,
  fp_calls (length ZF_gz_buffer37) ZF_gz_buffer37 [PA_u sz; PA_i r; PA_i e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_37n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i37 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_37n.
Qed.

 
Definition gb37_args (sz r e : Z) : list parg := [PA_u sz; PA_i r; PA_i e].
Lemma gb37_args_static : forall sz r e (szw x15 x16 x17 : word),
  0 <= sz < 2^32 -> bv_unsigned szw mod 2^32 = sz -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([szw; Z_to_bv 64 r; Z_to_bv 64 e; x15; x16; x17] ++ []) (gb37_args sz r e).
Proof.
  intros sz r e szw x15 x16 x17 H1 H2 H3 H4. cbn [app gb37_args Pf_iface.args_static].
  split; [cbn [Pf_iface.arg_static]; split; [exact H1 | exact H2]|].
  split; [apply arg_i37; exact H3|]. split; [apply arg_i37; exact H4| exact I].
Qed.
Lemma gb37_renders_args : forall sz r e, 0 <= sz < 2^32 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_buffer37 (gb37_args sz r e) (gb37_line sz r e).
Proof. intros. unfold gb37_args. apply gb37_renders; assumption. Qed.
Lemma gb37_fp_calls_args : forall sz r e,
  fp_calls (length ZF_gz_buffer37) ZF_gz_buffer37 (gb37_args sz r e) = [].
Proof. intros. unfold gb37_args. apply gb37_fp_calls. Qed.
