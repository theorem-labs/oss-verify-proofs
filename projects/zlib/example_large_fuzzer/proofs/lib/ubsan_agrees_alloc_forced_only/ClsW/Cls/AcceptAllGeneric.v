(** * The generic proofs for an accept-all classifier

    Every classifier image of the zlib release is the compile of ONE
    program, classifier.c, whose main is [_Exit(0)]: it answers yes on every
    input.  For such an image the facts below follow from one fact about the
    image, [accepts_all C], and, for the ones that name builds, from the
    agreement of those builds:

    - it is total ([classifier_total]), and it rejects no input
      ([rejects_fo]);
    - classifier A decides agreement of its two builds ([classifies]), from
      that agreement;
    - classifier B decides agreement of each published build with its
      original ([classifies_patch_diff]), from the hypothesis that each
      published build agrees with its original on every valid input.

    The shapes are those of theories/Shapes.v and theories/ClassifierShapes.v,
    applied to any image [C].  The fact [accepts_all C] for a given image is
    NOT proved here: it is a walk of that image's start-up to its
    [_Exit(0)]. *)
From Stdlib Require Import ZArith QArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase MemImageType StackLayout State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit FinInput Classifier Measure.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.ClsW.OSSV Require Import Images Shapes ClassifierShapes.
Import ListNotations.

(** [accepts_all C]: on every valid finite input, from every valid entry,
    every run of [C] exits 0. *)
Definition accepts_all (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f).

(** ** 1. The classifier is total *)

Lemma total_of_accepts_all : forall C, accepts_all C -> classifier_total C.
Proof. intros C H f Hf en Hen. left. exact (H f Hf en Hen). Qed.

(** ** 2. It rejects no input *)

Lemma accepts_all_accepts_fo : forall C f, accepts_all C -> valid_fin_input f -> accepts_fo C f.
Proof. intros C f H Hf en Hen. exact (H f Hf en Hen). Qed.

Lemma accepts_all_not_rejects : forall C f, accepts_all C -> ~ rejects_fo C f.
Proof. intros C f H [Hf Hna]. exact (Hna (accepts_all_accepts_fo C f H Hf)). Qed.

(** ** 3. It decides what holds on every valid input *)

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

(** *** Classifier A: its two builds agree *)

Lemma good_input_of_base : forall env O1 O2,
  strong_universal_error_free_T_scfg env O1 O2 ->
  forall f, valid_fin_input f -> good_input_s env O1 O2 (to_proc_input f).
Proof. intros env O1 O2 T f Hf en1 en2 H1 H2. exact (T en1 en2 (to_proc_input f) H1 H2 Hf). Qed.

Lemma classifies_of_accepts_all : forall env O1 O2 C,
  strong_universal_error_free_T_scfg env O1 O2 ->
  accepts_all C ->
  classifies env O1 O2 C.
Proof.
  intros env O1 O2 C T H. rewrite classifies_is_lps. unfold classifies_good_inputs_T_s.
  exact (decides_of_accepts_all C _ H (good_input_of_base env O1 O2 T)).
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

(** *** Two runs with the traces of a third have the same traces *)

Lemma trace_equiv_trans_sym : forall T1 T2 T3,
  trace_equiv T1 T2 -> trace_equiv T3 T2 -> trace_equiv T1 T3.
Proof. intros T1 T2 T3 H12 H32 t. specialize (H12 t). specialize (H32 t). tauto. Qed.

Lemma trace_equiv_sym_trans : forall T1 T2 T3,
  trace_equiv T2 T1 -> trace_equiv T2 T3 -> trace_equiv T1 T3.
Proof. intros T1 T2 T3 H21 H23 t. specialize (H21 t). specialize (H23 t). tauto. Qed.
