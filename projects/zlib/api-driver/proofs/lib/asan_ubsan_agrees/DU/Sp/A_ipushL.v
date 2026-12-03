(*         (Part D,           ): arm 20's note line, in U_zlines' small import cone (as A_rihL /        's A_notecntL: pp_zline
   stalls inside a larger cone). Image-independent: no addresses. *)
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

(** dsl.c  "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n" *)
Lemma zline_inf_push : forall wb flush inn cap rc left,
  -2^31 <= wb < 2^31 -> -2^31 <= flush < 2^31 -> 0 <= inn < 2^64 -> 0 <= cap < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= left < 2^64 ->
  renders ZF_inf_push_wb [PA_i wb; PA_i flush; PA_lu inn; PA_lu cap; PA_i rc; PA_lu left]
    (s"inf_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
     ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ [10]).
Proof. intros. pp_zline. Qed.

Print Assumptions zline_inf_push.
