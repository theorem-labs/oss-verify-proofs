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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A49_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_flush49 : list Z := str "gz_flush fl=%d rc=%d err=%d" ++ [10] ++ [0].

 
Definition fl49_line (fl r e : Z) : list Z :=
  s"gz_flush fl=" ++ sdecZ fl ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma fl49_line_len : forall fl r e, 1 <= zlength (fl49_line fl r e) <= 239.
Proof.
  intros fl r e. unfold fl49_line, zlength. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length fl) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length r) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ fl). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma fl49_line_bytes : forall fl r e, Forall (fun ch => 0 <= ch < 256) (fl49_line fl r e).
Proof.
  intros fl r e. unfold fl49_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition fl49_args (fl r e : Z) : list parg := [PA_i fl; PA_i r; PA_i e].

Lemma fl49_renders : forall fl r e, -2^31 <= fl < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_flush49 (fl49_args fl r e) (fl49_line fl r e).
Proof. intros. unfold fl49_line, fl49_args, ZF_gz_flush49. pp_zline. Qed.

Lemma fl49_fmt_static : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static S49_FMT ZF_gz_flush49 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fl49_fp_calls : forall fl r e, fp_calls (length ZF_gz_flush49) ZF_gz_flush49 (fl49_args fl r e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_49 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i49 : forall i, -2^31 <= i < 2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_49.
Qed.

 
Lemma fl49_args_static : forall fl r e (x15 x16 x17 : word),
  -2^31 <= fl < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static ([Z_to_bv 64 fl; Z_to_bv 64 r; Z_to_bv 64 e; x15; x16; x17] ++ []) (fl49_args fl r e).
Proof.
  intros fl r e x15 x16 x17 H1 H2 H3. cbn [app fl49_args OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static].
  split; [apply arg_i49; exact H1|]. split; [apply arg_i49; exact H2|].
  split; [apply arg_i49; exact H3| exact I].
Qed.
