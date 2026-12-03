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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A44_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_write44 : list Z := str "gz_write n=%lu sent=%d rc=%d err=%d" ++ [10] ++ [0].

 
Definition gw44_line (n sent r e : Z) : list Z :=
  s"gz_write n=" ++ udecZ n ++ s" sent=" ++ sdecZ sent ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma gw44_line_len : forall n sent r e, 1 <= zlength (gw44_line n sent r e) <= 239.
Proof.
  intros n sent r e. unfold gw44_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L1. pose proof (PA_model.sdecZ_length sent) as L2.
  pose proof (PA_model.sdecZ_length r) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ n). generalize dependent (sdecZ sent).
  generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gw44_line_bytes : forall n sent r e, Forall (fun ch => 0 <= ch < 256) (gw44_line n sent r e).
Proof.
  intros n sent r e. unfold gw44_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition gw44_args (n sent r e : Z) : list parg := [PA_lu n; PA_i sent; PA_i r; PA_i e].

Lemma gw44_renders : forall n sent r e, 0 <= n < 2^64 -> -2^31 <= sent < 2^31 -> -2^31 <= r < 2^31 ->
  -2^31 <= e < 2^31 -> renders ZF_gz_write44 (gw44_args n sent r e) (gw44_line n sent r e).
Proof. intros. unfold gw44_line, gw44_args, ZF_gz_write44. pp_zline. Qed.

Lemma gw44_fmt_static : Pf_iface.fmt_static S_FMT_GZW ZF_gz_write44 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gw44_fp_calls : forall n sent r e, fp_calls (length ZF_gz_write44) ZF_gz_write44 (gw44_args n sent r e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_44 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i44 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_44.
Qed.
Lemma arg_lu44 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H.
Qed.

 
Lemma gw44_args_static : forall n sent r e (x16 x17 : word),
  0 <= n < 2^64 -> -2^31 <= sent < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 n; Z_to_bv 64 sent; Z_to_bv 64 r; Z_to_bv 64 e; x16; x17] ++ [])
    (gw44_args n sent r e).
Proof.
  intros n sent r e x16 x17 H1 H2 H3 H4. cbn [app gw44_args Pf_iface.args_static].
  split; [apply arg_lu44; exact H1|]. split; [apply arg_i44; exact H2|].
  split; [apply arg_i44; exact H3|]. split; [apply arg_i44; exact H4| exact I].
Qed.
