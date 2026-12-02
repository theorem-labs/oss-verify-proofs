(*         (Part D,           ): arm 7's note line, as U_zlines does for the other arms (image-independent). *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** dsl.c:1000  "def_getdict rc=%d n=%u\n" *)
Lemma zline_def_getdict : forall rc n, -2^31 <= rc < 2^31 -> 0 <= n < 2^32 ->
  renders ZF_def_getdict_rc [PA_i rc; PA_u n] (s"def_getdict rc=" ++ sdecZ rc ++ s" n=" ++ udecZ n ++ [10]).
Proof. intros. pp_zline. Qed.
