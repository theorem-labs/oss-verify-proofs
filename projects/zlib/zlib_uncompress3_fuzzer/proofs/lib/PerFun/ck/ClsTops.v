(* SPDX-License-Identifier: MIT *)
(** * ck/ClsTops: the 12 classifier statements, from the classifier's walk

    [cls_walk]: the classifier program accepts every input ([OGen.accepts_all]); its walk is
    [ubsan_agrees_alloc_forced_only/ClsW/Cls/ClassifierWalks.ClsAccept.cls_accepts_all], which is about its own
    image and its own copy of [accepts_all]; both are these by conversion.  The six classifier images are one
    binary, checked below by computation, so this walk gives the six totality statements and the six bounds at 0.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith QArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import OGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.Cls Require
  ClassifierWalks.

(** The six classifier images are one binary. *)
Lemma cls_b_asan_is : Images.classifier_b_asan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_a_ubsan_is : Images.classifier_a_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_b_ubsan_is : Images.classifier_b_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_a_asan_ubsan_is : Images.classifier_a_asan_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_b_asan_ubsan_is : Images.classifier_b_asan_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.

(** The walk. *)
Lemma cls_walk : accepts_all Images.classifier_a_asan.
Proof. exact ClassifierWalks.ClsAccept.cls_accepts_all. Qed.

(** ** Totality (6) *)

Theorem asan_ca_total_holds : Statements.asan_ca_total.
Proof. exact (total3_of_accepts_all _ cls_walk). Qed.
Theorem asan_cb_total_holds : Statements.asan_cb_total.
Proof. unfold Statements.asan_cb_total. rewrite cls_b_asan_is. exact (total3_of_accepts_all _ cls_walk). Qed.
Theorem ubsan_ca_total_holds : Statements.ubsan_ca_total.
Proof. unfold Statements.ubsan_ca_total. rewrite cls_a_ubsan_is. exact (total3_of_accepts_all _ cls_walk).
  Qed.
Theorem ubsan_cb_total_holds : Statements.ubsan_cb_total.
Proof. unfold Statements.ubsan_cb_total. rewrite cls_b_ubsan_is. exact (total3_of_accepts_all _ cls_walk).
  Qed.
Theorem asan_ubsan_ca_total_holds : Statements.asan_ubsan_ca_total.
Proof. unfold Statements.asan_ubsan_ca_total. rewrite cls_a_asan_ubsan_is. exact (total3_of_accepts_all _
  cls_walk). Qed.
Theorem asan_ubsan_cb_total_holds : Statements.asan_ubsan_cb_total.
Proof. unfold Statements.asan_ubsan_cb_total. rewrite cls_b_asan_ubsan_is. exact (total3_of_accepts_all _
  cls_walk). Qed.

(** ** Bounds (6), at b = 0 *)

Theorem asan_bound_good_holds : Statements.asan_bound_good (0 # 1).
Proof. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_walk). Qed.
Theorem asan_bound_diff_holds : Statements.asan_bound_diff (0 # 1).
Proof. unfold Statements.asan_bound_diff. rewrite cls_b_asan_is. exact (rejects_at_most_zero_of_accepts_all _
  _ _ cls_walk). Qed.
Theorem ubsan_bound_good_holds : Statements.ubsan_bound_good (0 # 1).
Proof. unfold Statements.ubsan_bound_good. rewrite cls_a_ubsan_is. exact (rejects_at_most_zero_of_accepts_all
  _ _ _ cls_walk). Qed.
Theorem ubsan_bound_diff_holds : Statements.ubsan_bound_diff (0 # 1).
Proof. unfold Statements.ubsan_bound_diff. rewrite cls_b_ubsan_is. exact (rejects_at_most_zero_of_accepts_all
  _ _ _ cls_walk). Qed.
Theorem asan_ubsan_bound_good_holds : Statements.asan_ubsan_bound_good (0 # 1).
Proof. unfold Statements.asan_ubsan_bound_good. rewrite cls_a_asan_ubsan_is. exact
  (rejects_at_most_zero_of_accepts_all _ _ _ cls_walk). Qed.
Theorem asan_ubsan_bound_diff_holds : Statements.asan_ubsan_bound_diff (0 # 1).
Proof. unfold Statements.asan_ubsan_bound_diff. rewrite cls_b_asan_ubsan_is. exact
  (rejects_at_most_zero_of_accepts_all _ _ _ cls_walk). Qed.
