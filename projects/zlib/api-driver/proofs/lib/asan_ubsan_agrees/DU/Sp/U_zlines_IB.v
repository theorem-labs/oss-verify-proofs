(*                    arm 24's three note lines (dsl.c:1509 / 1520 / 1522), in U_zlines' form; image-independent (no literals). *)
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

(** dsl.c:1509  "inf_back init wb=%d rc=%d\n" *)
Lemma zline_ib_init : forall wb rc, -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_back_init_wb [PA_i wb; PA_i rc] (s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1520  "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n" *)
Lemma zline_ib_wb : forall wb inn pre rc rce, -2^31 <= wb < 2^31 -> 0 <= inn < 2^64 -> -2^31 <= pre < 2^31 ->
  -2^31 <= rc < 2^31 -> -2^31 <= rce < 2^31 ->
  renders ZF_inf_back_wb [PA_i wb; PA_lu inn; PA_i pre; PA_i rc; PA_i rce]
          (s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc
           ++ s" end=" ++ sdecZ rce ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1522  "  outn=%lu calls=%lu stopped=%d h=%016llx\n" *)
Lemma zline_ib_outn : forall outn calls stopped h, 0 <= outn < 2^64 -> 0 <= calls < 2^64 -> -2^31 <= stopped < 2^31 -> 0 <= h < 2^64 ->
  renders ZF_outn [PA_lu outn; PA_lu calls; PA_i stopped; PA_lu h]
          (s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ [10]).
Proof. intros. pp_zline. Qed.
