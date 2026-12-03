(* [comment removed for export]

 *)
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

(** dsl.c:837  "compress lvl=%d in=%lu\n" *)
Lemma zline_compress : forall lvl n,
  -2^31 <= lvl < 2^31 -> 0 <= n < 2^64 ->
  renders ZF_compress_lvl [PA_i lvl; PA_lu n] (s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:842  "  rc=%d dlen=%lu\n" *)
Lemma zline_rc_dlen : forall rc dlen,
  -2^31 <= rc < 2^31 -> 0 <= dlen < 2^64 ->
  renders ZF_rc [PA_i rc; PA_lu dlen] (s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dlen ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:864  "uncompress two=%d in=%lu used=%lu rc=%d\n" *)
Lemma zline_uncompress : forall two n used rc,
  -2^31 <= two < 2^31 -> 0 <= n < 2^64 -> 0 <= used < 2^64 -> -2^31 <= rc < 2^31 ->
  renders ZF_uncompress_two [PA_i two; PA_lu n; PA_lu used; PA_i rc]
          (s"uncompress two=" ++ sdecZ two ++ s" in=" ++ udecZ n ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
