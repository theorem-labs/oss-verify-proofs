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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A41_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_getc41 : list Z := str "gz_getc v=%u c=%d err=%d eof=%d" ++ [10] ++ [0].

 
Definition gc41_line (v : N) (c er ef : Z) : list Z :=
  s"gz_getc v=" ++ udecN v ++ s" c=" ++ sdecZ c ++ s" err=" ++ sdecZ er ++ s" eof=" ++ sdecZ ef ++ [10].

Lemma gc41_line_len : forall v c er ef, (1 <= length (udecN v) <= 20)%nat -> 1 <= zlength (gc41_line v c er ef) <= 239.
Proof.
  intros v c er ef LU. unfold gc41_line, zlength. cbv delta [DslBytes.byte] in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length c) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length er) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length ef) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecN v). generalize dependent (sdecZ c). generalize dependent (sdecZ er).
  generalize dependent (sdecZ ef). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gc41_line_bytes : forall v c er ef, Forall (fun ch => 0 <= ch < 256) (udecN v) ->
  Forall (fun ch => 0 <= ch < 256) (gc41_line v c er ef).
Proof.
  intros v c er ef BU. unfold gc41_line.
  repeat first [exact BU| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Definition gc41_args (v : N) (c er ef : Z) : list parg := [PA_u (Z.of_N v); PA_i c; PA_i er; PA_i ef].

Lemma gc41_renders_args : forall (v : N) c er ef, Z.of_N v < 2^31 -> -2^31 <= c < 2^31 -> -2^31 <= er < 2^31 ->
  -2^31 <= ef < 2^31 -> renders ZF_gz_getc41 (gc41_args v c er ef) (gc41_line v c er ef).
Proof. intros. unfold gc41_args, gc41_line, ZF_gz_getc41. pp_zline. Qed.

Lemma gc41_fmt_static : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static S41_FMT ZF_gz_getc41 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gc41_fp_calls_args : forall v c er ef,
  fp_calls (length ZF_gz_getc41) ZF_gz_getc41 (gc41_args v c er ef) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_41 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i41 : forall i, -2^31 <= i < 2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_41.
Qed.

Lemma gc41_args_static : forall (v : N) c er ef (x16 x17 : word), (v = 0%N \/ v = 1%N) ->
  -2^31 <= c < 2^31 -> -2^31 <= er < 2^31 -> -2^31 <= ef < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static ([Z_to_bv 64 (Z.of_N v); Z_to_bv 64 c; Z_to_bv 64 er; Z_to_bv 64 ef; x16; x17] ++ [])
    (gc41_args v c er ef).
Proof.
  intros v c er ef x16 x17 VB H2 H3 H4. cbn [app gc41_args OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static].
  split; [destruct VB as [-> | ->]; (split; [cbn; lia | vm_compute; reflexivity]) |].
  split; [apply arg_i41; exact H2|]. split; [apply arg_i41; exact H3|]. split; [apply arg_i41; exact H4| exact I].
Qed.

 
Lemma gc41_udec : forall v : N, (v = 0%N \/ v = 1%N) ->
  (1 <= length (udecN v) <= 20)%nat /\ Forall (fun ch => 0 <= ch < 256) (udecN v).
Proof.
  intros v [-> | ->]; (split; [vm_compute; lia | apply Forall_forall; intros ch Hch; vm_compute in Hch;
                               destruct Hch as [<-|[]]; lia]).
Qed.
