(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Import Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma zline_def_setdict : forall n rc adler, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_setdict_n [PA_lu n; PA_i rc; PA_lu adler]
    (s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof. intros. pp_zline. Qed.
