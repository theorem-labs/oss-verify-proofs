(* SPDX-License-Identifier: MIT *)
(** * ck/OClassic: every refusal question decided, by excluded middle

    [run_decided_classic]: every run's refusal questions are decided.  [OGen.halts_of_side] needs it to move a halting
    proof from [Env.alloc_forced_only] to [Env.forced_only].  The three lemmas are those of
    asan_agrees_alloc_forced_only/FO/FOCore.v, word for word; they are in a file of their own because that file is under
    the MIT licence and [ck/OGen] is not.

    Only [Classical_Prop.classic] (allowed).  No parameter, no unfinished proof. *)
From Stdlib Require Import ZArith List Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.

(** The filter's question, answered by excluded middle at every input and model. *)
Lemma refusal_decided_classic : forall cfg i m, refusal_decided cfg i m.
Proof.
  intros cfg i m _.
  destruct (classic (exists eff' m' evs',
                       syscall_spec i m (Ok eff' m' evs') /\ refusal_b i m (eff_ret eff') = false))
    as [Hex | Hno].
  - left. exact Hex.
  - right. intros eff' m' evs' Hspec.
    destruct (refusal_b i m (eff_ret eff')) eqn:E; [reflexivity |].
    exfalso. apply Hno. exists eff', m', evs'. split; [exact Hspec | exact E].
Qed.

Lemma decided_from_classic : forall cfg segs c, decided_from cfg segs c.
Proof. intros cfg segs c tr c' x8 _ _. apply refusal_decided_classic. Qed.

Lemma run_decided_classic : forall cfg img lim en inp, run_decided cfg img lim en inp.
Proof.
  intros cfg [segs pc ph] lim [sp brk0 mbase rnd] inp. cbn [run_decided].
  apply decided_from_classic.
Qed.
