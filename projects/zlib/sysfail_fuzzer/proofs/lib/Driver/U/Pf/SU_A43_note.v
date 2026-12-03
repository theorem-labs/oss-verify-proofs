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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A43_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_gets43 : list Z := str "gz_gets len=%u null=%d err=%d eof=%d" ++ [10] ++ [0].

 
Definition gg43_line (len nl e eo : Z) : list Z :=
  s"gz_gets len=" ++ udecZ len ++ s" null=" ++ sdecZ nl ++ s" err=" ++ sdecZ e ++ s" eof=" ++ sdecZ eo ++ [10].

Lemma gg43_line_len : forall len nl e eo, 1 <= zlength (gg43_line len nl e eo) <= 239.
Proof.
  intros len nl e eo. unfold gg43_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length len) as L1. pose proof (PA_model.sdecZ_length nl) as L2.
  pose proof (PA_model.sdecZ_length e) as L3. pose proof (PA_model.sdecZ_length eo) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ len). generalize dependent (sdecZ nl). generalize dependent (sdecZ e).
  generalize dependent (sdecZ eo). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gg43_line_bytes : forall len nl e eo, Forall (fun ch => 0 <= ch < 256) (gg43_line len nl e eo).
Proof.
  intros len nl e eo. unfold gg43_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition gg43_args (len nl e eo : Z) : list parg := [PA_u len; PA_i nl; PA_i e; PA_i eo].

Lemma gg43_renders : forall len nl e eo, 0 <= len < 2^32 -> -2^31 <= nl < 2^31 -> -2^31 <= e < 2^31 ->
  -2^31 <= eo < 2^31 -> renders ZF_gz_gets43 (gg43_args len nl e eo) (gg43_line len nl e eo).
Proof. intros. unfold gg43_line, gg43_args, ZF_gz_gets43. pp_zline. Qed.

Lemma gg43_fmt_static : Pf_iface.fmt_static S43_FMT ZF_gz_gets43 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gg43_fp_calls : forall len nl e eo, fp_calls (length ZF_gz_gets43) ZF_gz_gets43 (gg43_args len nl e eo) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_43 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i43 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_43.
Qed.
Lemma arg_u43 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_43. apply Z.mod_small. exact H.
Qed.

 
Lemma gg43_args_static : forall len nl e eo (x16 x17 : word),
  0 <= len < 2^32 -> -2^31 <= nl < 2^31 -> -2^31 <= e < 2^31 -> -2^31 <= eo < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 len; Z_to_bv 64 nl; Z_to_bv 64 e; Z_to_bv 64 eo; x16; x17] ++ [])
    (gg43_args len nl e eo).
Proof.
  intros len nl e eo x16 x17 H1 H2 H3 H4. cbn [app gg43_args Pf_iface.args_static].
  split; [apply arg_u43; exact H1|]. split; [apply arg_i43; exact H2|].
  split; [apply arg_i43; exact H3|]. split; [apply arg_i43; exact H4| exact I].
Qed.

 
Lemma gg43_what_static : Pf_iface.str_static S43_LINE (s"  line") = true.
Proof. vm_compute. reflexivity. Qed.
