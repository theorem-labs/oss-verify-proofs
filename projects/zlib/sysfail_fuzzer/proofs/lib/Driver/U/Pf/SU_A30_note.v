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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A30_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZF_fget30 : list Z := str "file_get present=%d size=%lu" ++ [10] ++ [0].

Definition fget30_line (p z : Z) : list Z := s"file_get present=" ++ sdecZ p ++ s" size=" ++ udecZ z ++ [10].

Lemma fget30_line_len : forall p z, 1 <= zlength (fget30_line p z) <= 239.
Proof.
  intros p z. unfold fget30_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length p) as L1. pose proof (PA_model.udecZ_length z) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ p). generalize dependent (udecZ z). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma fget30_line_bytes : forall p z, Forall (fun ch => 0 <= ch < 256) (fget30_line p z).
Proof.
  intros p z. unfold fget30_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition fget30_args (p z : Z) : list parg := [PA_i p; PA_lu z].

Lemma fget30_renders_args : forall p z, -2^31 <= p < 2^31 -> 0 <= z < 2^64 ->
  renders ZF_fget30 (fget30_args p z) (fget30_line p z).
Proof. intros. unfold fget30_line, ZF_fget30, fget30_args. pp_zline. Qed.

Lemma fget30_fmt_static : Pf_iface.fmt_static S30_FMT ZF_fget30 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fget30_fp_calls_args : forall p z, fp_calls (length ZF_fget30) ZF_fget30 (fget30_args p z) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_30n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.
Lemma arg_i30 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_30n.
Qed.
Lemma arg_lu30 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.

Lemma fget30_args_static : forall p z (x14 x15 x16 x17 : word), -2^31 <= p < 2^31 -> 0 <= z < 2^64 ->
  Pf_iface.args_static ([Z_to_bv 64 p; Z_to_bv 64 z; x14; x15; x16; x17] ++ []) (fget30_args p z).
Proof.
  intros p z x14 x15 x16 x17 H1 H2. cbn [app fget30_args Pf_iface.args_static].
  split; [apply arg_i30; exact H1|]. split; [apply arg_lu30; exact H2| exact I].
Qed.

Lemma rep30_static : Pf_iface.str_static S30_REP (s"  bytes") = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rep30_len : (Datatypes.length (s"  bytes") <= 64)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
