(*         (Part D,           ): arm 6's note line, in A13_line's small import cone (pp_zline stalls on the same goal inside
   A6's larger one). Image-independent: no addresses. *)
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

(** dsl.c:984  "def_setdict n=%lu rc=%d adler=%08lx\n" *)
Lemma zline_def_setdict : forall n rc adler, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_setdict_n [PA_lu n; PA_i rc; PA_lu adler]
    (s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof. intros. pp_zline. Qed.
