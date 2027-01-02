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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A45_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ZF_gz_fwrite45 : list Z := str "gz_fwrite size=%lu n=%lu ov=%d rc=%lu err=%d" ++ [10] ++ [0].

 
Definition fw45_line (sz ni ov r e : Z) : list Z :=
  s"gz_fwrite size=" ++ udecZ sz ++ s" n=" ++ udecZ ni ++ s" ov=" ++ sdecZ ov ++ s" rc=" ++ udecZ r ++ s" err=" ++ sdecZ e
  ++ [10].

Lemma fw45_line_len : forall sz ni ov r e, 1 <= zlength (fw45_line sz ni ov r e) <= 239.
Proof.
  intros sz ni ov r e. unfold fw45_line, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length sz) as L1. pose proof (PA_model.udecZ_length ni) as L2.
  pose proof (PA_model.sdecZ_length ov) as L3. pose proof (PA_model.udecZ_length r) as L4.
  pose proof (PA_model.sdecZ_length e) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (udecZ sz). generalize dependent (udecZ ni). generalize dependent (sdecZ ov).
  generalize dependent (udecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma fw45_line_bytes : forall sz ni ov r e, Forall (fun ch => 0 <= ch < 256) (fw45_line sz ni ov r e).
Proof.
  intros sz ni ov r e. unfold fw45_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition fw45_args (sz ni ov r e : Z) : list parg := [PA_lu sz; PA_lu ni; PA_i ov; PA_lu r; PA_i e].

Lemma fw45_renders : forall sz ni ov r e, 0 <= sz < 2^64 -> 0 <= ni < 2^64 -> -2^31 <= ov < 2^31 -> 0 <= r < 2^64 ->
  -2^31 <= e < 2^31 -> renders ZF_gz_fwrite45 (fw45_args sz ni ov r e) (fw45_line sz ni ov r e).
Proof. intros. unfold fw45_line, fw45_args, ZF_gz_fwrite45. pp_zline. Qed.

Lemma fw45_fmt_static : Pf_iface.fmt_static S45_FMT ZF_gz_fwrite45 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fw45_fp_calls : forall sz ni ov r e, fp_calls (length ZF_gz_fwrite45) ZF_gz_fwrite45 (fw45_args sz ni ov r e) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_45 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i45 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_45.
Qed.
Lemma arg_lu45 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H.
Qed.

 
Lemma fw45_args_static : forall sz ni ov r e (x17 : word),
  0 <= sz < 2^64 -> 0 <= ni < 2^64 -> -2^31 <= ov < 2^31 -> 0 <= r < 2^64 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 sz; Z_to_bv 64 ni; Z_to_bv 64 ov; Z_to_bv 64 r; Z_to_bv 64 e; x17] ++ [])
    (fw45_args sz ni ov r e).
Proof.
  intros sz ni ov r e x17 H1 H2 H3 H4 H5. cbn [app fw45_args Pf_iface.args_static].
  split; [apply arg_lu45; exact H1|]. split; [apply arg_lu45; exact H2|].
  split; [apply arg_i45; exact H3|]. split; [apply arg_lu45; exact H4|].
  split; [apply arg_i45; exact H5| exact I].
Qed.
