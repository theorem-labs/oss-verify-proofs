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

 
Lemma zline_ib_init : forall wb rc, -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_back_init_wb [PA_i wb; PA_i rc] (s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

 
Lemma zline_ib_wb : forall wb inn pre rc rce, -2^31 <= wb < 2^31 -> 0 <= inn < 2^64 -> -2^31 <= pre < 2^31 ->
  -2^31 <= rc < 2^31 -> -2^31 <= rce < 2^31 ->
  renders ZF_inf_back_wb [PA_i wb; PA_lu inn; PA_i pre; PA_i rc; PA_i rce]
          (s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc
           ++ s" end=" ++ sdecZ rce ++ [10]).
Proof. intros. pp_zline. Qed.

 
Lemma zline_ib_outn : forall outn calls stopped h, 0 <= outn < 2^64 -> 0 <= calls < 2^64 -> -2^31 <= stopped < 2^31 -> 0 <= h < 2^64 ->
  renders ZF_outn [PA_lu outn; PA_lu calls; PA_i stopped; PA_lu h]
          (s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ [10]).
Proof. intros. pp_zline. Qed.
