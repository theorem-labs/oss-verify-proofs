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

 
Lemma zline_done : forall (what : list Z) (done text time xf os xlen hcrc : Z),
  zlength what <= 16 -> -2^31 <= done < 2^31 -> -2^31 <= text < 2^31 -> 0 <= time < 2^64 -> -2^31 <= xf < 2^31 ->
  -2^31 <= os < 2^31 -> 0 <= xlen < 2^32 -> -2^31 <= hcrc < 2^31 ->
  renders ZF_done [PA_s what; PA_i done; PA_i text; PA_lu time; PA_i xf; PA_i os; PA_u xlen; PA_i hcrc]
    (s"  " ++ what ++ s" done=" ++ sdecZ done ++ s" text=" ++ sdecZ text ++ s" time=" ++ udecZ time ++ s" xf=" ++ sdecZ xf
     ++ s" os=" ++ sdecZ os ++ s" xlen=" ++ udecZ xlen ++ s" hcrc=" ++ sdecZ hcrc ++ [10]).
Proof. intros. pose proof (zlength_nonneg' what). pp_zline. Qed.
