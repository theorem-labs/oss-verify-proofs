(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: the Require of Images removed, as another of its Requires already loads it (the
   Import of Images kept). *)
(* Modified by Theorem Labs, 2026-12: the seven Print Assumptions commands at the end and their heading comment are
   removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/AcceptAllGeneric.v, SHA-256
   68e01e9f82938e76ef4e206a855625dee598932e86683714de9c94088c36185d; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/AcceptAllGeneric.v, SHA-256
   118d28b63769d05b5209b4311ee3e7ae1e1ec4e3301bb3bf883e681eb0cc6823; with the module paths of this target. *)
(** The statements about a classifier that answers yes on every input.  For such
    an image the classifier statements follow from one fact about the image,
    [accepts_all C], and, for those that name builds, from the agreement of
    those builds:

    - the rejects bound is 0 ([classifier_rejects_at_most]), and the maybe set is empty ([maybe_empty]);
    - it decides any property that holds on every valid input ([decides_fo]);
    - classifier B decides agreement of each published build with its original ([classifies_patch_diff]), with unpatched
      originals, from the hypothesis that each published build agrees with its original on every valid input.

    Every shape is the one of theories/Shapes.v or theories/ClassifierShapes.v,
    applied to any image [C].  The fact [accepts_all C] for a given image is NOT
    proved here: it is a walk of that image's start-up to its [_Exit(0)], or an
    equality with an image whose walk is done.  No axiom, no parameter, no
    unfinished proof. *)
From Stdlib Require Import ZArith QArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase MemImageType StackLayout State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit FinInput Classifier Measure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.OSSV Require
  StatementForms
  ClassifierShapes.
Import StatementForms.Images
  StatementForms.Shapes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.OSSV.ClassifierShapes.
Import ListNotations.

(** [accepts_all C]: on every valid finite input, from every valid entry,
    every run of [C] exits 0. *)
Definition accepts_all (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f).

(** ** The rejects bound is 0, and the maybe set is empty *)

Lemma accepts_all_accepts_fo : forall C f, accepts_all C -> valid_fin_input f -> accepts_fo C f.
Proof. intros C f H Hf en Hen. exact (H f Hf en Hen). Qed.

Lemma accepts_all_not_rejects : forall C f, accepts_all C -> ~ rejects_fo C f.
Proof. intros C f H [Hf Hna]. exact (Hna (accepts_all_accepts_fo C f H Hf)). Qed.

Lemma rejects_at_most_zero_of_accepts_all : forall C w M,
  accepts_all C -> classifier_rejects_at_most C w M 0.
Proof.
  intros C w M H l _ Hall.
  destruct l as [| f l].
  - rewrite sum_weights_nil. rewrite Qmult_0_l. apply Qle_refl.
  - exfalso. exact (accepts_all_not_rejects C f H (Hall f (or_introl eq_refl))).
Qed.

Lemma maybe_empty_of_accepts_all : forall C, accepts_all C -> maybe_empty C.
Proof.
  intros C H f (Hf & Hna & _). exact (Hna (accepts_all_accepts_fo C f H Hf)).
Qed.

(** ** The property that the classifier decides *)

(** An accept-all classifier decides any property that holds on every valid
    input. *)
Lemma decides_of_accepts_all : forall C (spec : ProcInput -> Prop),
  accepts_all C ->
  (forall f, valid_fin_input f -> spec (to_proc_input f)) ->
  decides_fo C spec.
Proof.
  intros C spec H Hspec f Hf en Hen. split.
  - split; [intros _; exact (Hspec f Hf) | intros _; exact (H f Hf en Hen)].
  - left. exact (H f Hf en Hen).
Qed.

(** *** Classifier B, with unpatched originals: from the agreement of each
    published build with its original on every valid input *)

Lemma classifies_patch_diff_of_accepts_all : forall env O1 P1 O2 P2 C,
  (forall f, valid_fin_input f ->
     agree_s env O1 P1 source_alloc_limit (to_proc_input f)
     /\ agree_s env O2 P2 target_alloc_limit (to_proc_input f)) ->
  accepts_all C ->
  classifies_patch_diff env O1 P1 O2 P2 C.
Proof.
  intros env O1 P1 O2 P2 C Hag H. rewrite classifies_patch_diff_is_lps.
  unfold classifies_patch_diff_T_s.
  exact (decides_of_accepts_all C _ H Hag).
Qed.

(** ** Planted negatives: the conclusions need [accepts_all]; a reject-all
    hypothesis, or a swapped argument, does not type-check *)

Definition rejects_all (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f).

Section Negatives.
  Variables (C O1 P1 O2 P2 : Image) (env : SpuriousCfg) (w : FinProcInput -> Q) (M : Q).
  Hypothesis Hrej : rejects_all C.
  Fail Check (rejects_at_most_zero_of_accepts_all C w M Hrej).
  Fail Check (maybe_empty_of_accepts_all C Hrej).
  Hypothesis Hacc : accepts_all C.
  Hypothesis Hag : forall f, valid_fin_input f ->
     agree_s env O1 P1 source_alloc_limit (to_proc_input f)
     /\ agree_s env O2 P2 target_alloc_limit (to_proc_input f).
  (* the argument order is O1 P1 O2 P2: the original first, then its published build *)
  Check (classifies_patch_diff_of_accepts_all env O1 P1 O2 P2 C Hag Hacc : classifies_patch_diff env O1 P1 O2 P2 C).
  Fail Check (classifies_patch_diff_of_accepts_all env O1 P1 O2 P2 C Hag Hacc : classifies_patch_diff env P1 O1 O2 P2 C).
  Fail Check (classifies_patch_diff_of_accepts_all env O1 P1 O2 P2 C Hag Hacc : classifies_patch_diff env O2 P2 O1 P1 C).
End Negatives.
