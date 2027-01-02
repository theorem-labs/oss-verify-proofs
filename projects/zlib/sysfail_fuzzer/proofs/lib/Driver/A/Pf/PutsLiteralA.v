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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A47_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsDriverWalkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma ps47A_fmt_static :
  A_nsiteS.fmt_staticA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverWalkA.SA47_NFMT
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A47_note.ZF_gz_puts47 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mod64_mod32_47A : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i47A : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [A_nsiteS.arg_staticA]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_47A.
Qed.

Lemma arg_lu47A : forall u, 0 <= u < 2^64 -> A_nsiteS.arg_staticA (Z_to_bv 64 u) (PA_lu u).
Proof.
  intros u H. cbn [A_nsiteS.arg_staticA]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H.
Qed.

Lemma ps47A_args_static : forall n r e (x15 x16 x17 : word),
  0 <= n < 2^64 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  A_nsiteS.args_staticA ([Z_to_bv 64 n; Z_to_bv 64 r; Z_to_bv 64 e; x15; x16; x17] ++ [])
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A47_note.ps47_args n r e).
Proof.
  intros n r e x15 x16 x17 H1 H2 H3.
  cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A47_note.ps47_args A_nsiteS.args_staticA].
  split; [apply arg_lu47A; exact H1|]. split; [apply arg_i47A; exact H2|].
  split; [apply arg_i47A; exact H3| exact I].
Qed.
