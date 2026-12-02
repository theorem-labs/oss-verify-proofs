(*                       the r2 info line's rendering (image-free; the imports of 11-15 DU/Sp/U_zlines.v, whose zline_info is the
   11-15 twin with the crctab field). api-driver.dsl.c fa6ddf48 l.783: "info flags=%08lx cbound=%lu\n". *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZF_info_flags_r2 : list Z := str "info flags=%08lx cbound=%lu" ++ [10] ++ [0].

Lemma zline_info_r2 : forall flags cb,
  0 <= flags < 2^32 -> 0 <= cb < 2^64 ->
  renders ZF_info_flags_r2 [PA_lu flags; PA_lu cb] (s"info flags=" ++ DslZlib.hex8 flags ++ s" cbound=" ++ udecZ cb ++ [10]).
Proof.
  intros. pp_zline.
Qed.
