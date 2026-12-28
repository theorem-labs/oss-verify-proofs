(* SPDX-License-Identifier: MIT *)
(** * ck/OTops: 29 of the 30 statements of checksum_fuzzer, by composition

    Each statement is proved from per-build facts, taken here as [Section]
    hypotheses, and from facts about the one model ([OModel]), proved.
    The hypotheses are what the walks must give:
    - [side_ok] of each build against the one model ([OGen.side_ok]), at
      [Env.alloc_forced_only] and at each budget a statement reads (plain:
      2 GiB and 16 GiB; UBSan, ASan, ASan+UBSan: 16 GiB and 512 GiB).
      The halting statements read [halts_within_budget], at the setting
      that refuses least, which [OGen.halts_of_side] gives from the
      forced-only fact;
    - [accepts_all] of the accept-all classifier image (one walk; the six
      classifier images are one binary, checked below by computation).
    Every top is one application of a generic lemma of [OGen]; no top
    unfolds a semantics.  The 30th, [plain_halts_may_fail], reads
    [Env.may_fail]; [ck/PlainMF] proves it from the plain tree walk, with
    no per-build fact at that setting.

    After [End Tops] each theorem takes the hypotheses it uses as arguments;
    [ck/Tops] applies them to the facts that the walk statements give.  Their
    axioms are only the allowed ones: [Classical_Prop.classic] and Rocq's
    primitive integers, strings and arrays (which the images use).  The check
    runs outside lib/: a
    [Print Assumptions] in a lib/ file costs about as much as reading every
    proof it loads. *)
From Stdlib Require Import ZArith QArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.checksum_fuzzer Require Statements Images Distribution.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTraces OModel OGen.
Import ListNotations.

(** ** The model, per input *)

(** Memory refused only when forced: no request of this driver is. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition T_fo : ProcInput -> TSet := fun inp => model o_forced (in_argv inp) (in_fs inp).

Lemma T_fo_ends_02 : forall inp, ends_in Exits.ok_or_refused (T_fo inp).
Proof. intros inp. exact (model_ends_in_02 _ _ _). Qed.

Lemma in_any_02 : forall c, In c [exit_code 0; exit_code 2] -> In c Exits.any.
Proof.
  intros c [<- | [<- | []]]; apply HaltsAllowed.in_byte_codes; lia.
Qed.

Lemma T_fo_ends_any : forall inp, ends_in Exits.any (T_fo inp).
Proof. intros inp. exact (ends_in_mono _ _ _ in_any_02 (model_ends_in_02 _ _ _)). Qed.

(** ** The images: originals and classifiers *)

(** Each original is its published build (the same bytes). *)
Lemma plain_original_is : Images.plain_original = Images.plain. Proof. reflexivity. Qed.
Lemma ubsan_original_is : Images.ubsan_original = Images.ubsan. Proof. reflexivity. Qed.
Lemma asan_original_is : Images.asan_original = Images.asan. Proof. reflexivity. Qed.
Lemma asan_ubsan_original_is : Images.asan_ubsan_original = Images.asan_ubsan. Proof. reflexivity. Qed.

(** The six classifier images are one binary. *)
Lemma cls_b_asan_is : Images.classifier_b_asan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_a_ubsan_is : Images.classifier_a_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_b_ubsan_is : Images.classifier_b_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_a_asan_ubsan_is : Images.classifier_a_asan_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.
Lemma cls_b_asan_ubsan_is : Images.classifier_b_asan_ubsan = Images.classifier_a_asan. Proof. reflexivity. Qed.

Section Tops.

(** *** Per-build facts: what the walks give *)

Hypothesis plain_fo_2g : side_ok Env.alloc_forced_only Images.plain Budgets.Asan.lim_source T_fo.
Hypothesis plain_fo_16g : side_ok Env.alloc_forced_only Images.plain Budgets.Standard.lim_source T_fo.

Hypothesis ubsan_fo_16g : side_ok Env.alloc_forced_only Images.ubsan Budgets.Standard.lim_source T_fo.
Hypothesis ubsan_fo_512g : side_ok Env.alloc_forced_only Images.ubsan Budgets.Standard.lim_target T_fo.

Hypothesis asan_fo_16g : side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_source T_fo.
Hypothesis asan_fo_512g : side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_target T_fo.

Hypothesis asan_ubsan_fo_16g : side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_source T_fo.
Hypothesis asan_ubsan_fo_512g : side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_target T_fo.

Hypothesis cls_accepts_all : accepts_all Images.classifier_a_asan.

(** *** Halting (8) *)

Theorem plain_halts_holds : Statements.plain_halts.
Proof using plain_fo_16g. ltac2:(PinC.pin_clear [@plain_fo_16g]). exact (halts_of_side _ _ _ _ _ plain_fo_16g
  T_fo_ends_02). Qed.
Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof using ubsan_fo_16g. ltac2:(PinC.pin_clear [@ubsan_fo_16g]). exact (halts_of_side _ _ _ _ _ ubsan_fo_16g
  T_fo_ends_02). Qed.
Theorem asan_halts_holds : Statements.asan_halts.
Proof using asan_fo_16g. ltac2:(PinC.pin_clear [@asan_fo_16g]). exact (halts_of_side _ _ _ _ _ asan_fo_16g
  T_fo_ends_02). Qed.
Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof using asan_ubsan_fo_16g. ltac2:(PinC.pin_clear [@asan_ubsan_fo_16g]). exact (halts_of_side _ _ _ _ _
  asan_ubsan_fo_16g T_fo_ends_02). Qed.

Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof using plain_fo_16g. ltac2:(PinC.pin_clear [@plain_fo_16g]). exact (halts_of_side _ _ _ _ _ plain_fo_16g
  T_fo_ends_any). Qed.
Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof using ubsan_fo_16g. ltac2:(PinC.pin_clear [@ubsan_fo_16g]). exact (halts_of_side _ _ _ _ _ ubsan_fo_16g
  T_fo_ends_any). Qed.
Theorem asan_halts_any_exit_holds : Statements.asan_halts_any_exit.
Proof using asan_fo_16g. ltac2:(PinC.pin_clear [@asan_fo_16g]). exact (halts_of_side _ _ _ _ _ asan_fo_16g
  T_fo_ends_any). Qed.
Theorem asan_ubsan_halts_any_exit_holds : Statements.asan_ubsan_halts_any_exit.
Proof using asan_ubsan_fo_16g. ltac2:(PinC.pin_clear [@asan_ubsan_fo_16g]). exact (halts_of_side _ _ _ _ _
  asan_ubsan_fo_16g T_fo_ends_any). Qed.

(** *** Agreement (3): transitivity through the one model *)

Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof using plain_fo_16g ubsan_fo_512g. ltac2:(PinC.pin_clear [@plain_fo_16g; @ubsan_fo_512g]). exact
  (agrees_in_of_sides _ _ _ _ _ _ plain_fo_16g ubsan_fo_512g). Qed.
Theorem asan_agrees_alloc_forced_only_holds : Statements.asan_agrees_alloc_forced_only.
Proof using plain_fo_2g asan_fo_512g. ltac2:(PinC.pin_clear [@plain_fo_2g; @asan_fo_512g]). exact (agrees_in_of_sides _
  _ _ _ _ _ plain_fo_2g asan_fo_512g). Qed.
Theorem asan_ubsan_agrees_alloc_forced_only_holds : Statements.asan_ubsan_agrees_alloc_forced_only.
Proof using plain_fo_2g asan_ubsan_fo_512g. ltac2:(PinC.pin_clear [@plain_fo_2g; @asan_ubsan_fo_512g]). exact
  (agrees_in_of_sides _ _ _ _ _ _ plain_fo_2g asan_ubsan_fo_512g). Qed.

(** *** Classifier totality (6) *)

Theorem asan_ca_total_holds : Statements.asan_ca_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). exact (total3_of_accepts_all _ cls_accepts_all).
  Qed.
Theorem asan_cb_total_holds : Statements.asan_cb_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_cb_total. rewrite
  cls_b_asan_is. exact (total3_of_accepts_all _ cls_accepts_all). Qed.
Theorem ubsan_ca_total_holds : Statements.ubsan_ca_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.ubsan_ca_total. rewrite
  cls_a_ubsan_is. exact (total3_of_accepts_all _ cls_accepts_all). Qed.
Theorem ubsan_cb_total_holds : Statements.ubsan_cb_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.ubsan_cb_total. rewrite
  cls_b_ubsan_is. exact (total3_of_accepts_all _ cls_accepts_all). Qed.
Theorem asan_ubsan_ca_total_holds : Statements.asan_ubsan_ca_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_ubsan_ca_total. rewrite
  cls_a_asan_ubsan_is. exact (total3_of_accepts_all _ cls_accepts_all). Qed.
Theorem asan_ubsan_cb_total_holds : Statements.asan_ubsan_cb_total.
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_ubsan_cb_total. rewrite
  cls_b_asan_ubsan_is. exact (total3_of_accepts_all _ cls_accepts_all). Qed.

(** *** Classifier A soundness (3): the base agreement of the originals *)

Theorem asan_ca_sound_holds : Statements.asan_ca_sound.
Proof using plain_fo_16g asan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @asan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.asan_ca_sound. rewrite plain_original_is, asan_original_is.
  exact (ca_sound_of_sides _ _ _ _ _ plain_fo_16g asan_fo_512g cls_accepts_all).
Qed.
Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof using plain_fo_16g ubsan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @ubsan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.ubsan_ca_sound. rewrite plain_original_is, ubsan_original_is, cls_a_ubsan_is.
  exact (ca_sound_of_sides _ _ _ _ _ plain_fo_16g ubsan_fo_512g cls_accepts_all).
Qed.
Theorem asan_ubsan_ca_sound_holds : Statements.asan_ubsan_ca_sound.
Proof using plain_fo_16g asan_ubsan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @asan_ubsan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.asan_ubsan_ca_sound. rewrite plain_original_is, asan_ubsan_original_is, cls_a_asan_ubsan_is.
  exact (ca_sound_of_sides _ _ _ _ _ plain_fo_16g asan_ubsan_fo_512g cls_accepts_all).
Qed.

(** *** Classifier B soundness (3): each build agrees with itself *)

Theorem asan_cb_sound_holds : Statements.asan_cb_sound.
Proof using plain_fo_16g asan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @asan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.asan_cb_sound. rewrite plain_original_is, asan_original_is, cls_b_asan_is.
  exact (cb_sound_of_sides _ _ _ _ _ plain_fo_16g asan_fo_512g cls_accepts_all).
Qed.
Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof using plain_fo_16g ubsan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @ubsan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.ubsan_cb_sound. rewrite plain_original_is, ubsan_original_is, cls_b_ubsan_is.
  exact (cb_sound_of_sides _ _ _ _ _ plain_fo_16g ubsan_fo_512g cls_accepts_all).
Qed.
Theorem asan_ubsan_cb_sound_holds : Statements.asan_ubsan_cb_sound.
Proof using plain_fo_16g asan_ubsan_fo_512g cls_accepts_all. ltac2:(PinC.pin_clear [@plain_fo_16g; @asan_ubsan_fo_512g;
  @cls_accepts_all]).
  unfold Statements.asan_ubsan_cb_sound. rewrite plain_original_is, asan_ubsan_original_is, cls_b_asan_ubsan_is.
  exact (cb_sound_of_sides _ _ _ _ _ plain_fo_16g asan_ubsan_fo_512g cls_accepts_all).
Qed.

(** *** Classifier bounds (6), at b = 0 *)

Theorem asan_bound_good_holds : Statements.asan_bound_good (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). exact (rejects_at_most_zero_of_accepts_all _ _ _
  cls_accepts_all). Qed.
Theorem asan_bound_diff_holds : Statements.asan_bound_diff (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_bound_diff. rewrite
  cls_b_asan_is. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_accepts_all). Qed.
Theorem ubsan_bound_good_holds : Statements.ubsan_bound_good (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.ubsan_bound_good. rewrite
  cls_a_ubsan_is. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_accepts_all). Qed.
Theorem ubsan_bound_diff_holds : Statements.ubsan_bound_diff (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.ubsan_bound_diff. rewrite
  cls_b_ubsan_is. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_accepts_all). Qed.
Theorem asan_ubsan_bound_good_holds : Statements.asan_ubsan_bound_good (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_ubsan_bound_good. rewrite
  cls_a_asan_ubsan_is. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_accepts_all). Qed.
Theorem asan_ubsan_bound_diff_holds : Statements.asan_ubsan_bound_diff (0 # 1).
Proof using cls_accepts_all. ltac2:(PinC.pin_clear [@cls_accepts_all]). unfold Statements.asan_ubsan_bound_diff. rewrite
  cls_b_asan_ubsan_is. exact (rejects_at_most_zero_of_accepts_all _ _ _ cls_accepts_all). Qed.

End Tops.

(** After the Section: a top is a function of the facts it uses. *)
Check plain_halts_holds.
Check asan_agrees_alloc_forced_only_holds.
Check asan_cb_sound_holds.
