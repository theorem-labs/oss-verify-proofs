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

 
Lemma zline_tin : forall tin tout adler dtype, 0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= adler < 2^64 -> -2^31 <= dtype < 2^31 ->
  renders ZF_tin [PA_lu tin; PA_lu tout; PA_lu adler; PA_i dtype]
    (s"  tin=" ++ udecZ tin ++ s" tout=" ++ udecZ tout ++ s" adler=" ++ DslZlib.hex8 adler ++ s" dtype=" ++ sdecZ dtype ++ [10]).
Proof. intros. pp_zline. Qed.
