(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition copy_line (tag : list Z) (rc : Z) : list Z := tag ++ sdecZ rc ++ DslZlib.nl.


 
Lemma zline_def_copy : forall rc, -2^31 <= rc < 2^31 -> renders ZF_def_copy_rc [PA_i rc] (copy_line (s"def_copy rc=") rc).
Proof. intros. unfold copy_line, DslZlib.nl. pp_zline. Qed.

 
Lemma zline_inf_copy : forall rc, -2^31 <= rc < 2^31 -> renders ZF_inf_copy_rc [PA_i rc] (copy_line (s"inf_copy rc=") rc).
Proof. intros. unfold copy_line, DslZlib.nl. pp_zline. Qed.
