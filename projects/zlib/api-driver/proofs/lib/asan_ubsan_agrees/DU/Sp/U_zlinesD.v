(*         (Part D,           ): the deflate arms' note lines rendered (U_zlines' pattern, the deflate side) *)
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

(** dsl.c:968  "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)
Lemma zline_def_tune : forall g l n c rc, -2^31 <= g < 2^31 -> -2^31 <= l < 2^31 -> -2^31 <= n < 2^31 -> -2^31 <= c < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_tune_g [PA_i g; PA_i l; PA_i n; PA_i c; PA_i rc]
          (s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:900  "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" *)
Lemma zline_def_new : forall lv wb ml st pl rc, -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st < 2^31 ->
  -2^31 <= pl < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_def_new_lvl [PA_i lv; PA_i wb; PA_i ml; PA_i st; PA_i pl; PA_i rc]
          (s"def_new lvl=" ++ sdecZ lv ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st
           ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:544  "  msg none\n" *)
Lemma zline_msg_none : renders ZF_msg_none [] (s"  msg none" ++ [10]).
Proof. pp_zline. Qed.

(** want_def's create note  "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n" *)
Lemma zline_want_def : forall lv wb ml st rc, -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_want_def_lvl [PA_i lv; PA_i wb; PA_i ml; PA_i st; PA_i rc]
          (s"want_def lvl=" ++ sdecZ lv ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
