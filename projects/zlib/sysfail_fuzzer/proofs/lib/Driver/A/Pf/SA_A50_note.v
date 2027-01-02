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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A52_H.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_walk.        
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_seek50A : list Z := str "gz_seek whence=%d off=%lld rc=%lld err=%d" ++ [10] ++ [0].

 
Definition seek50A_line (wh off r e : Z) : list Z :=
  s"gz_seek whence=" ++ sdecZ wh ++ s" off=" ++ sdecZ off ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma seek50A_fmt_static :
  A_nsiteS.fmt_staticA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_walk.SA50_NFMT ZF_gz_seek50A = true.
Proof. vm_compute. reflexivity. Qed.

Lemma seek50A_line_len : forall wh off r e, 1 <= zlength (seek50A_line wh off r e) <= 239.
Proof.
  intros wh off r e. unfold seek50A_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wh) as L1. pose proof (PA_model.sdecZ_length off) as L2.
  pose proof (PA_model.sdecZ_length r) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ wh). generalize dependent (sdecZ off). generalize dependent (sdecZ r).
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma seek50A_line_bytes : forall wh off r e, Forall (fun ch => 0 <= ch < 256) (seek50A_line wh off r e).
Proof.
  intros. unfold seek50A_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma seek50A_renders : forall wh off r e, -2^31 <= wh < 2^31 -> -2^63 <= off < 2^63 -> -2^63 <= r < 2^63 ->
  -2^31 <= e < 2^31 ->
  renders ZF_gz_seek50A [PA_i wh; PA_li off; PA_li r; PA_i e] (seek50A_line wh off r e).
Proof. intros. unfold seek50A_line, ZF_gz_seek50A. pp_lineU52. Qed.

Lemma seek50A_fp_calls : forall wh off r e,
  fp_calls (length ZF_gz_seek50A) ZF_gz_seek50A [PA_i wh; PA_li off; PA_li r; PA_i e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_50A : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i50A : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [A_nsiteS.arg_staticA]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_50A.
Qed.
Lemma arg_li50A : forall i, -2^63 <= i < 2^63 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_li i).
Proof.
  intros i H. cbn [A_nsiteS.arg_staticA]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). reflexivity.
Qed.

 
Definition seek50A_args (wh off r e : Z) : list parg := [PA_i wh; PA_li off; PA_li r; PA_i e].
Lemma seek50A_args_static : forall wh off r e (x16 x17 : word),
  -2^31 <= wh < 2^31 -> -2^63 <= off < 2^63 -> -2^63 <= r < 2^63 -> -2^31 <= e < 2^31 ->
  A_nsiteS.args_staticA ([Z_to_bv 64 wh; Z_to_bv 64 off; Z_to_bv 64 r; Z_to_bv 64 e; x16; x17] ++ [])
    (seek50A_args wh off r e).
Proof.
  intros wh off r e x16 x17 H1 H2 H3 H4. cbn [app seek50A_args A_nsiteS.args_staticA].
  split; [apply arg_i50A; exact H1|]. split; [apply arg_li50A; exact H2|].
  split; [apply arg_li50A; exact H3|]. split; [apply arg_i50A; exact H4| exact I].
Qed.
Lemma seek50A_renders_args : forall wh off r e, -2^31 <= wh < 2^31 -> -2^63 <= off < 2^63 -> -2^63 <= r < 2^63 ->
  -2^31 <= e < 2^31 -> renders ZF_gz_seek50A (seek50A_args wh off r e) (seek50A_line wh off r e).
Proof. intros. unfold seek50A_args. apply seek50A_renders; assumption. Qed.
Lemma seek50A_fp_calls_args : forall wh off r e,
  fp_calls (length ZF_gz_seek50A) ZF_gz_seek50A (seek50A_args wh off r e) = [].
Proof. intros. unfold seek50A_args. apply seek50A_fp_calls. Qed.
