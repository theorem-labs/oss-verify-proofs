(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/TopLevelGen.v (lines 20-23: side_ok, with a setting, an image and a halting part added) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ClsW/Cls/AcceptAllGeneric.v (lines 35-40, 47-48, 55-65, 80-88: accepts_all and four lemmas, two of them with new proofs), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other definitions and lemmas are new. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/OGen.v, SHA-256
   3419347d25daf03724246073a3ec7520aba7ecf0b162faa1146408dcf7b603d4; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/OGen.v, SHA-256
   59fd1480a278318104d97323b03b5b1a4c84c131ee71907316c9030cd57d4224; with the module paths of this target. *)
(** * ck/OGen: the generic tops

    THE PER-BUILD FACT.  [side_ok cfg img lim T]: at every valid entry and
    input, the run of [img] with budget [lim], the environment refusing what
    [cfg] lets it refuse,
    - has exactly the traces of the model [T inp];
    - reaches no error;
    - halts: every execution exits, with a status that the model's traces
      allow (for every exit set [S] that [T inp] ends in).
    The third part is what an inductive realization of [T inp] gives
    ([ShapeAlg.realizes] and its relatives: every derivation is finite, so
    every execution reaches a halted state; [ShapeHaltsA.realizes_must_exit]).
    Trace equality alone does not give it: a run that also loops forever
    without output has the same finite traces.

    [T] takes the input only, not the entry: the model is entry-free, so two
    runs of one build at two entries have the same traces.  That is the
    self-agreement that the classifier-B statements need.

    THE TOPS.  Each statement shape follows from per-build facts by one
    lemma here:
    - halting ([halts_within_budget]): [halts_of_side], from the build's
      [side_ok] at any setting ([Env.may_fail] or [Env.alloc_forced_only])
      and the model's [ends_in];
    - halting whatever the environment refuses ([halts_may_fail]):
      [halts_may_fail_of_side], from [side_ok] at [Env.may_fail];
    - agreement ([agrees_in]): [agrees_in_of_sides], from the two builds'
      [side_ok] against the same [T], by transitivity of [trace_equiv];
    - classifier totality and bounds: [total3_of_accepts_all],
      [rejects_at_most_zero_of_accepts_all], from [accepts_all] of the
      classifier image;
    - classifier soundness: [ca_sound_of_sides] and [cb_sound_of_sides],
      from [accepts_all] and the two builds' [side_ok] at the shipped
      budgets (16 GiB, 512 GiB).

    Image-free.  Only [Classical_Prop.classic] (allowed), through
    [run_decided_classic]: moving a halting proof from
    [Env.alloc_forced_only] to [Env.forced_only] needs every refusal
    question decided, as in FO/FOCore.  No parameter, no unfinished proof. *)
From Stdlib Require Import ZArith QArith List Classical_Prop.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit HaltsAllowed FinInput Classifier Measure.
From OSSVerify.Core Require Import Images Shapes ClassifierShapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import OTraces OClassic.
Import ListNotations.

(** ** The per-build fact *)

Definition side_ok (cfg : SpuriousCfg) (img : Image) (lim : Z) (T : ProcInput -> TSet) : Prop :=
  forall en inp,
    valid_entry img en inp ->
    valid_input inp ->
    trace_equiv (bh_traces (run_scfg cfg img lim en inp)) (T inp)
    /\ error_free (run_scfg cfg img lim en inp)
    /\ (forall S, ends_in S (T inp) -> must_exit_in_scfg cfg S img lim en inp).

(** ** Halting *)

(** From [side_ok] at any setting of the environment: [halts_within_budget]
    reads [forced_only_cfg], which refuses least, so it follows from halting
    where more is refused ([Env.alloc_forced_only], [Env.may_fail]). *)
Theorem halts_of_side : forall cfg lim S img T,
  side_ok cfg img lim T ->
  (forall inp, ends_in S (T inp)) ->
  halts_within_budget lim S img.
Proof.
  intros cfg lim S img T H HE en inp Hen Hi _.
  apply (must_exit_in_scfg_mono forced_only_cfg cfg S img lim en inp
           (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
  exact (proj2 (proj2 (H en inp Hen Hi)) S (HE inp)).
Qed.

Theorem halts_may_fail_of_side : forall S img T,
  side_ok Env.may_fail img source_alloc_limit T ->
  (forall inp, ends_in S (T inp)) ->
  halts_may_fail S img.
Proof.
  intros S img T H HE en inp Hen Hi.
  exact (proj2 (proj2 (H en inp Hen Hi)) S (HE inp)).
Qed.

(** ** Agreement, by transitivity through the one model *)

Theorem agrees_in_of_sides : forall cfg limP limS P S T,
  side_ok cfg P limP T -> side_ok cfg S limS T -> agrees_in cfg limP limS P S.
Proof.
  intros cfg limP limS P S T HP HS enP enS inp HvP HvS Hi _.
  destruct (HP enP inp HvP Hi) as (HtP & HeP & _).
  destruct (HS enS inp HvS Hi) as (HtS & HeS & _).
  split; [exact HeP|]. split; [exact HeS|].
  intros tr. rewrite (HtP tr), (HtS tr). reflexivity.
Qed.

(** The base agreement the classifier statements read: shipped budgets, no
    budget premise. *)
Theorem base_of_sides : forall cfg P S T,
  side_ok cfg P source_alloc_limit T -> side_ok cfg S target_alloc_limit T ->
  strong_universal_error_free_T_scfg cfg P S.
Proof.
  intros cfg P S T HP HS enP enS inp HvP HvS Hi.
  destruct (HP enP inp HvP Hi) as (HtP & HeP & _).
  destruct (HS enS inp HvS Hi) as (HtS & HeS & _).
  split; [exact HeP|]. split; [exact HeS|].
  intros tr. rewrite (HtP tr), (HtS tr). reflexivity.
Qed.

(** A build agrees with itself at any two entries: the model is entry-free. *)
Lemma agree_s_self_of_side : forall cfg X lim T inp,
  side_ok cfg X lim T -> valid_input inp -> agree_s cfg X X lim inp.
Proof.
  intros cfg X lim T inp H Hi. split.
  - intros en en' Hen Hen'.
    destruct (H en inp Hen Hi) as (A & _ & _). destruct (H en' inp Hen' Hi) as (B & _ & _).
    intros tr. rewrite (A tr), (B tr). reflexivity.
  - split; [tauto|]. split; tauto.
Qed.

(** ** Classifiers that accept every input

    [accepts_all C]: on every valid finite input, from every valid entry,
    every run of [C] exits 0 (the walk of the accept-all classifier's
    start-up to its exit(0)). *)
Definition accepts_all (C : Image) : Prop :=
  forall f : FinProcInput,
    valid_fin_input f ->
    forall en : ExecEntry,
      valid_entry C en (to_proc_input f) ->
      must_exit_with_scfg forced_only_cfg verdict_accept C classifier_alloc_limit en (to_proc_input f).

Lemma total3_of_accepts_all : forall C, accepts_all C -> classifier_total3 C.
Proof. intros C H f Hf en Hen. left. exact (H f Hf en Hen). Qed.

Lemma accepts_all_not_rejects : forall C f, accepts_all C -> ~ rejects_fo C f.
Proof. intros C f H [Hf Hna]. apply Hna. intros en Hen. exact (H f Hf en Hen). Qed.

Lemma rejects_at_most_zero_of_accepts_all : forall C w M,
  accepts_all C -> classifier_rejects_at_most C w M 0.
Proof.
  intros C w M H l _ Hall.
  destruct l as [| f l].
  - rewrite sum_weights_nil. rewrite Qmult_0_l. apply Qle_refl.
  - exfalso. exact (accepts_all_not_rejects C f H (Hall f (or_introl eq_refl))).
Qed.

(** A classifier that accepts every input decides any property that every
    valid input has. *)
Lemma decides_of_accepts_all : forall C (spec : ProcInput -> Prop),
  accepts_all C ->
  (forall f, valid_fin_input f -> spec (to_proc_input f)) ->
  decides_fo C spec.
Proof.
  intros C spec H Hspec f Hf en Hen. split.
  - split; [intros _; exact (Hspec f Hf) | intros _; exact (H f Hf en Hen)].
  - left. exact (H f Hf en Hen).
Qed.

Theorem ca_sound_of_sides : forall cfg P S C T,
  side_ok cfg P source_alloc_limit T -> side_ok cfg S target_alloc_limit T ->
  accepts_all C ->
  classifies_good_inputs_sound cfg P S C.
Proof.
  intros cfg P S C T HP HS HC.
  apply classifies_good_inputs_sound_of_classifies. rewrite classifies_is_lps.
  apply (decides_of_accepts_all C _ HC).
  intros f Hf en1 en2 H1 H2. exact (base_of_sides cfg P S T HP HS en1 en2 (to_proc_input f) H1 H2 Hf).
Qed.

Theorem cb_sound_of_sides : forall cfg P S C T,
  side_ok cfg P source_alloc_limit T -> side_ok cfg S target_alloc_limit T ->
  accepts_all C ->
  classifies_patch_diff_sound cfg P P S S C.
Proof.
  intros cfg P S C T HP HS HC.
  apply classifies_patch_diff_sound_of_exact. rewrite classifies_patch_diff_is_lps.
  apply (decides_of_accepts_all C _ HC).
  intros f Hf. split.
  - exact (agree_s_self_of_side cfg P source_alloc_limit T _ HP Hf).
  - exact (agree_s_self_of_side cfg S target_alloc_limit T _ HS Hf).
Qed.
