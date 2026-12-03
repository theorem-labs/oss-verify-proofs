(*         (Part D,           ): the copy arms' note lines (arm 12 "def_copy rc=%d\n", arm 23 "inf_copy rc=%d\n"), in
   U_zlines' small import cone (pp_zline stalls inside the arms' larger ones); copy_line's length / byte facts are in
   A_copyT. Image-independent: no addresses. *)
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

(** a copy arm's note line: the tag, the rc in decimal, the newline (the models' text) *)
Definition copy_line (tag : list Z) (rc : Z) : list Z := tag ++ sdecZ rc ++ DslZlib.nl.


(** dsl.c:1190  "def_copy rc=%d\n" *)
Lemma zline_def_copy : forall rc, -2^31 <= rc < 2^31 -> renders ZF_def_copy_rc [PA_i rc] (copy_line (s"def_copy rc=") rc).
Proof. intros. unfold copy_line, DslZlib.nl. pp_zline. Qed.

(** dsl.c:1472  "inf_copy rc=%d\n" *)
Lemma zline_inf_copy : forall rc, -2^31 <= rc < 2^31 -> renders ZF_inf_copy_rc [PA_i rc] (copy_line (s"inf_copy rc=") rc).
Proof. intros. unfold copy_line, DslZlib.nl. pp_zline. Qed.
