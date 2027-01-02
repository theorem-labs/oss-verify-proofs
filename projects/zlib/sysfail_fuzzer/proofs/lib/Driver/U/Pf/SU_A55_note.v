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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A55_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZF_gz_direct55 : list Z := str "gz_direct rc=%d err=%d" ++ [10] ++ [0].

Definition gd55_line (r e : Z) : list Z := s"gz_direct rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].

Lemma gd55_line_len : forall r e, 1 <= zlength (gd55_line r e) <= 239.
Proof.
  intros r e. unfold gd55_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L2. pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gd55_line_bytes : forall r e, Forall (fun ch => 0 <= ch < 256) (gd55_line r e).
Proof.
  intros r e. unfold gd55_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition gd55_args (r e : Z) : list parg := [PA_i r; PA_i e].

Lemma gd55_renders_args : forall r e, -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders ZF_gz_direct55 (gd55_args r e) (gd55_line r e).
Proof. intros. unfold gd55_line, gd55_args, ZF_gz_direct55. pp_zline. Qed.

Lemma gd55_fmt_static : Pf_iface.fmt_static S55_FMT ZF_gz_direct55 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gd55_fp_calls_args : forall r e, fp_calls (length ZF_gz_direct55) ZF_gz_direct55 (gd55_args r e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma gd55_args_static : forall r e (x14 x15 x16 x17 : word),
  -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 r; Z_to_bv 64 e; x14; x15; x16; x17] ++ []) (gd55_args r e).
Proof.
  intros r e x14 x15 x16 x17 H3 H4. cbn [app gd55_args Pf_iface.args_static].
  split; [apply SU_A37_note.arg_i37; exact H3|]. split; [apply SU_A37_note.arg_i37; exact H4| exact I].
Qed.
