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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A39_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_read39 : list Z := str "gz_read len=%u rc=%d err=%d eof=%d" ++ [10] ++ [0].

 
Definition rd39_line (n r e f : Z) : list Z :=
  s"gz_read len=" ++ udecZ n ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ s" eof=" ++ sdecZ f ++ [10].

Lemma rd39_line_len : forall n r e f, 1 <= zlength (rd39_line n r e f) <= 239.
Proof.
  intros n r e f. unfold rd39_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3. pose proof (PA_model.sdecZ_length f) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma rd39_line_bytes : forall n r e f, Forall (fun ch => 0 <= ch < 256) (rd39_line n r e f).
Proof.
  intros n r e f. unfold rd39_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition rd39_args (n r e f : Z) : list parg := [PA_u n; PA_i r; PA_i e; PA_i f].

Lemma rd39_renders : forall n r e f, 0 <= n < 2^32 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  renders ZF_gz_read39 (rd39_args n r e f) (rd39_line n r e f).
Proof. intros. unfold rd39_line, rd39_args, ZF_gz_read39. pp_zline. Qed.

Lemma rd39_fmt_static : Pf_iface.fmt_static S39_FMT ZF_gz_read39 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rd39_fp_calls : forall n r e f, fp_calls (length ZF_gz_read39) ZF_gz_read39 (rd39_args n r e f) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_39 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i39 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_39.
Qed.
Lemma arg_u39 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_39. apply Z.mod_small. exact H.
Qed.

 
Lemma rd39_args_static : forall n r e f (x16 x17 : word),
  0 <= n < 2^32 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 n; Z_to_bv 64 r; Z_to_bv 64 e; Z_to_bv 64 f; x16; x17] ++ [])
    (rd39_args n r e f).
Proof.
  intros n r e f x16 x17 H1 H2 H3 H4. cbn [app rd39_args Pf_iface.args_static].
  split; [apply arg_u39; exact H1|]. split; [apply arg_i39; exact H2|].
  split; [apply arg_i39; exact H3|]. split; [apply arg_i39; exact H4| exact I].
Qed.
