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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A38_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_setparams38 : list Z := str "gz_setparams lvl=%d st=%d rc=%d err=%d" ++ [10] ++ [0].

 
Definition sp38_line (lv st r e : Z) : list Z :=
  s"gz_setparams lvl=" ++ sdecZ lv ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma sp38_line_len : forall lv st r e, 1 <= zlength (sp38_line lv st r e) <= 239.
Proof.
  intros lv st r e. unfold sp38_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length lv) as L1. pose proof (PA_model.sdecZ_length st) as L2.
  pose proof (PA_model.sdecZ_length r) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ lv). generalize dependent (sdecZ st). generalize dependent (sdecZ r).
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma sp38_line_bytes : forall lv st r e, Forall (fun ch => 0 <= ch < 256) (sp38_line lv st r e).
Proof.
  intros lv st r e. unfold sp38_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma sp38_renders : forall lv st r e, -2^31 <= lv < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_setparams38 [PA_i lv; PA_i st; PA_i r; PA_i e] (sp38_line lv st r e).
Proof. intros. unfold sp38_line, ZF_gz_setparams38. pp_zline. Qed.

Lemma sp38_fmt_static : Pf_iface.fmt_static S38_FMT ZF_gz_setparams38 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sp38_fp_calls : forall lv st r e,
  fp_calls (length ZF_gz_setparams38) ZF_gz_setparams38 [PA_i lv; PA_i st; PA_i r; PA_i e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_38 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i38 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_38.
Qed.

 
Definition sp38_args (lv st r e : Z) : list parg := [PA_i lv; PA_i st; PA_i r; PA_i e].
Lemma sp38_args_static : forall lv st r e (x16 x17 : word),
  -2^31 <= lv < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 lv; Z_to_bv 64 st; Z_to_bv 64 r; Z_to_bv 64 e; x16; x17] ++ []) (sp38_args lv st r e).
Proof.
  intros lv st r e x16 x17 H1 H2 H3 H4. cbn [app sp38_args Pf_iface.args_static].
  split; [apply arg_i38; exact H1|]. split; [apply arg_i38; exact H2|].
  split; [apply arg_i38; exact H3|]. split; [apply arg_i38; exact H4| exact I].
Qed.
Lemma sp38_renders_args : forall lv st r e, -2^31 <= lv < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= r < 2^31 ->
  -2^31 <= e < 2^31 -> renders ZF_gz_setparams38 (sp38_args lv st r e) (sp38_line lv st r e).
Proof. intros. unfold sp38_args. apply sp38_renders; assumption. Qed.
Lemma sp38_fp_calls_args : forall lv st r e,
  fp_calls (length ZF_gz_setparams38) ZF_gz_setparams38 (sp38_args lv st r e) = [].
Proof. intros. unfold sp38_args. apply sp38_fp_calls. Qed.
