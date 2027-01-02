(* Copyright (c) 2026 Theorem Labs, PBC *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: 81 of its 123 lines of code are new or changed; from linux-process-semantics theories/EquivalenceDefinition/Classifier.v *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   comments that gave a merged file's path give its new place; 2 comments are reworded. *)
(** * ClassifierShapes: the statements about a named classifier (the library's copy of theories/ClassifierShapes.v)

    theories/Shapes.v leaves the classifier open: [agreement_decidable] says
    that SOME program decides the agreeing inputs, and a harness's
    Characterise.v states [classifies] and [classifier_rejects_at_most] for
    any program [C] as definitions, not claims.  A classifier statement
    names ONE program, a published riscv64 binary of the harness, and makes
    a claim about it (docs/statements.md, "Classifier statements").

    A classifier answers yes, no or maybe: it exits 0 for yes, 1 for no and
    2 for maybe.  A crash, a hang or another exit code is not an answer.
    At one valid entry, an answer is an exit code that every run there
    gives.  Each pair of builds has two classifiers, A and B, and
    these statements about them:
    - each always answers ([classifier_total3]);
    - each is sound: a yes means the property holds, and where the property
      holds the answer is never no ([classifies_good_inputs_sound] for A,
      [classifies_patch_diff_sound] for B);
    - the inputs on which it gives no firm answer weigh at most [b]
      ([maybe_at_most]), or, with no input distribution, there are none
      ([maybe_empty]);
    - the inputs it does not accept weigh at most [b]
      ([Shapes.classifier_rejects_at_most], which counts no and maybe).
    A's property is that the two ORIGINALS agree, the builds of the pair
    without the patches ([Shapes.good_input]); B's is that each published
    build agrees with its original ([Classifier.agree_s]).

    THESE SHAPES ARE COPIES. The linux-process-semantics (lps) that this release pins (release.yaml, semantics) does not
    have their definitions; a later lps has them. So this file carries the text of those definitions, in module
    [LpsBet618] at the end. theories/ClassifierShapes.v proves each shape equal to its copy by [reflexivity], and [oft
    lint] checks the text there, not in this copy.

    The exact forms come first ([classifier_total] and [classifies_patch_diff]). The lemmas of
    theories/ClassifierShapes.v prove each new statement, with a maybe bound of 0, from a proof of an exact statement,
    and assume nothing.

    StatementForms.v (module Shapes) keeps the memory budgets and [classifier_rejects_at_most] of theories/Shapes.v. The
    statements use the files of theories/, and the code of those files, not of these copies, enters their fingerprints.
    Nothing in this file is assumed, and no proof is left unfinished. *)
From Stdlib Require Import ZArith QArith List.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase MemImageType StackLayout State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit FinInput Classifier Measure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.OSSV Require
  StatementForms.
Import StatementForms.Images
  StatementForms.Shapes.
Import ListNotations.

(** ** The exact forms

    Two answers, decided exactly. No statement of this release is stated in these forms. *)

(** [classifier_total C]: on every valid finite input, from every valid
    entry, every execution of [C] exits 0, or every execution exits 1. *)
Definition classifier_total (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f)
      \/ must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f).

(** [classifies_patch_diff env plain_o plain san_o san C]: [C] decides
    exactly the inputs on which both published builds agree with their
    originals: it exits 0 if they do and 1 if they do not. *)
Definition classifies_patch_diff (env : SpuriousCfg) (plain_o plain san_o san C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      (must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en
         (to_proc_input f)
       <-> agree_s env plain_o plain source_alloc_limit (to_proc_input f)
           /\ agree_s env san_o san target_alloc_limit (to_proc_input f))
      /\ (must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en
            (to_proc_input f)
          \/ must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en
               (to_proc_input f)).

Lemma classifies_patch_diff_is_lps : forall env plain_o plain san_o san C,
  classifies_patch_diff env plain_o plain san_o san C
  = LinuxProcessSemantics.EquivalenceDefinition.Classifier.classifies_patch_diff_T_s
      env plain_o plain san_o san C.
Proof. reflexivity. Qed.

(** ** Yes, no or maybe *)

(** The maybe exit code, exit(2), written plain, as [verdict_accept] is.
    lps: [Classifier.verdict_maybe]. *)
Definition verdict_maybe : word := Z_to_bv 64 2.

(** Totality with three answers: on every valid finite input, at every
    valid entry, every run of [C] exits 0, every run exits 1, or every run
    exits 2.  lps: [Classifier.classifier_total3_T_fo]. *)
Definition classifier_total3 (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f)
      \/ must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f)
      \/ must_exit_with_scfg forced_only_cfg verdict_maybe C classifier_alloc_limit en (to_proc_input f).

(** No at every valid entry.  lps: [Classifier.says_no_fo]. *)
Definition says_no (C : Image) (f : FinProcInput) : Prop :=
  forall en,
    valid_entry C en (to_proc_input f) ->
    must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f).

(** The maybe set: the valid finite inputs that get neither yes at every
    valid entry ([Classifier.accepts_fo]) nor no at every valid entry.  A
    crash, a hang and mixed answers put an input here too.  lps:
    [Classifier.maybe_fo]. *)
Definition maybe_input (C : Image) (f : FinProcInput) : Prop :=
  valid_fin_input f /\ ~ accepts_fo C f /\ ~ says_no C f.

(** Soundness: on every valid finite input, at every valid entry, a yes
    means that the input has the property, and an input that has the
    property never gets a no.  lps: [Classifier.sound_fo]. *)
Definition sound (C : Image) (spec : ProcInput -> Prop) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en,
      valid_entry C en (to_proc_input f) ->
      (must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f)
       -> spec (to_proc_input f))
      /\ (spec (to_proc_input f)
          -> ~ must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f)).

(** Classifier A is sound for agreement of the two originals.  lps:
    [Classifier.classifies_good_inputs_sound_T_s]. *)
Definition classifies_good_inputs_sound (env : SpuriousCfg) (plain_o san_o C : Image) : Prop :=
  sound C (good_input_s env plain_o san_o).

(** Classifier B is sound for agreement of each published build with its
    original.  lps: [Classifier.classifies_patch_diff_sound_T_s]. *)
Definition classifies_patch_diff_sound (env : SpuriousCfg) (plain_o plain san_o san C : Image) : Prop :=
  sound C (fun inp => agree_s env plain_o plain source_alloc_limit inp
                      /\ agree_s env san_o san target_alloc_limit inp).

(** With no input distribution: no valid input is a maybe input.  lps:
    [Classifier.maybe_empty_T_fo]. *)
Definition maybe_empty (C : Image) : Prop := forall f, ~ maybe_input C f.

(** With an input distribution [w] of total [M]: the maybe inputs weigh at
    most [b] of [M], counted over every list of them whose cores are
    distinct.  lps: [Measure.maybe_bound_T_fo]. *)
Definition maybe_at_most (C : Image) (w : FinProcInput -> Q) (M b : Q) : Prop :=
  forall l : list FinProcInput,
    List.NoDup (List.map fin_core l) ->
    (forall f, In f l -> maybe_input C f) ->
    (sum_weights w l <= b * M)%Q.

(** ** The lps text that these shapes copy

    The same text as module [LpsBet618] of theories/ClassifierShapes.v, where [oft lint] checks it: definitions that a
    later lps has in its theories/EquivalenceDefinition/Classifier.v and Measure.v. theories/ClassifierShapes.v proves
    each shape above equal to it. *)
Module LpsBet618.
Definition verdict_maybe : word := Z_to_bv 64 2.

Definition classifier_total3_T_fo (Cl : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en,
      valid_entry Cl en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept Cl classifier_alloc_limit en (to_proc_input f)
      \/ must_exit_with_scfg forced_only_cfg verdict_reject Cl classifier_alloc_limit en (to_proc_input f)
      \/ must_exit_with_scfg forced_only_cfg verdict_maybe Cl classifier_alloc_limit en (to_proc_input f).

Definition says_no_fo (C : Image) (f : FinProcInput) : Prop :=
  forall en,
    valid_entry C en (to_proc_input f) ->
    must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f).

Definition maybe_fo (C : Image) (f : FinProcInput) : Prop :=
  valid_fin_input f /\ ~ accepts_fo C f /\ ~ says_no_fo C f.

Definition sound_fo (C : Image) (spec : ProcInput -> Prop) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en,
      valid_entry C en (to_proc_input f) ->
      (must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f)
       -> spec (to_proc_input f))
      /\ (spec (to_proc_input f)
          -> ~ must_exit_with_scfg forced_only_cfg verdict_reject C classifier_alloc_limit en (to_proc_input f)).

Definition maybe_empty_T_fo (C : Image) : Prop := forall f, ~ maybe_fo C f.

Definition classifies_good_inputs_sound_T_s (cfg : SpuriousCfg) (O1 O2 C : Image) : Prop :=
  sound_fo C (good_input_s cfg O1 O2).

Definition classifies_patch_diff_sound_T_s (cfg : SpuriousCfg) (O1 P1 O2 P2 C : Image) : Prop :=
  sound_fo C (fun inp => agree_s cfg O1 P1 source_alloc_limit inp
                         /\ agree_s cfg O2 P2 target_alloc_limit inp).

Definition maybe_bound_T_fo (C : Image) (w : FinProcInput -> Q) (M b : Q) : Prop :=
  forall l : list FinProcInput,
    List.NoDup (List.map fin_core l) ->
    (forall f, In f l -> maybe_fo C f) ->
    (sum_weights w l <= b * M)%Q.
End LpsBet618.

