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

 
Lemma zline_adler_z : forall az a1 a2 ac,
  0 <= az < 2^32 -> 0 <= a1 < 2^32 -> 0 <= a2 < 2^32 -> 0 <= ac < 2^32 ->
  renders ZF_adler_z [PA_lu az; PA_lu a1; PA_lu a2; PA_lu ac]
          (s"  adler_z=" ++ DslZlib.hex8 az ++ s" a1=" ++ DslZlib.hex8 a1 ++ s" a2=" ++ DslZlib.hex8 a2 ++ s" comb=" ++ DslZlib.hex8 ac ++ [10]).
Proof. intros. pp_zline. Qed.

 
Lemma zline_crc_z : forall cz c1 c2 cc gen cg,
  0 <= cz < 2^32 -> 0 <= c1 < 2^32 -> 0 <= c2 < 2^32 -> 0 <= cc < 2^32 -> 0 <= gen < 2^32 -> 0 <= cg < 2^32 ->
  renders ZF_crc_z [PA_lu cz; PA_lu c1; PA_lu c2; PA_lu cc; PA_lu gen; PA_lu cg]
          (s"  crc_z=" ++ DslZlib.hex8 cz ++ s" c1=" ++ DslZlib.hex8 c1 ++ s" c2=" ++ DslZlib.hex8 c2 ++ s" comb=" ++ DslZlib.hex8 cc
           ++ s" gen=" ++ DslZlib.hex8 gen ++ s" op=" ++ DslZlib.hex8 cg ++ [10]).
Proof. intros. pp_zline. Qed.
