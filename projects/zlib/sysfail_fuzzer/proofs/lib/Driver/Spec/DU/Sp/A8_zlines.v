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

 
Lemma zline_def_header : forall wb xlen nm cm hcrc rw rc,
  -2^31 <= wb < 2^31 -> 0 <= xlen < 2^32 -> -2^31 <= nm < 2^31 -> -2^31 <= cm < 2^31 -> -2^31 <= hcrc < 2^31 ->
  -2^31 <= rw < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_def_header_wb [PA_i wb; PA_u xlen; PA_i nm; PA_i cm; PA_i hcrc; PA_i rw; PA_i rc]
          (s"def_header wb=" ++ sdecZ wb ++ s" xlen=" ++ udecZ xlen ++ s" name=" ++ sdecZ nm ++ s" comm=" ++ sdecZ cm
           ++ s" hcrc=" ++ sdecZ hcrc ++ s" rw=" ++ sdecZ rw ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
