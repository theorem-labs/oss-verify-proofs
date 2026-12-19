(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
Import Exc ListNotations.

Record policy := {
  account : Type;
  steps : node -> State.Model -> resp -> State.Model -> list event -> Prop;
  sound : node -> State.Model -> Prop;
  funded : account -> State.Model -> Prop;
  update : node -> resp -> account -> account -> Prop
}.

Definition direct : policy :=
  {| account := unit; steps := nstep; sound := nsafe;
     funded := fun _ _ => True; update := fun _ _ _ _ => True |}.

Definition shadow (budget : nat) advance : policy :=
  {| account := (footprint * alw)%type; steps := nstepA; sound := nsafeA budget;
     funded := fun p => acct_ok budget (fst p) (snd p);
     update := fun n r p p' => advance n r (fst p) (fst p') /\ alw_le (snd p) (snd p') |}.

Section Services.
Variable env : policy.

(* Every possible response preserves the account. A returning execution
   needs only one successful path through the service. *)
Fixpoint safe {A} (t : itree node (exc A)) (p : account env) (mo : State.Model)
    (Q : A -> account env -> State.Model -> Prop) : Prop :=
  funded env p mo /\
  match t with
  | Ret Unr => True
  | Ret (Ok a) => Q a p mo
  | Vis n k => sound env n mo /\
      forall r mo' evs, steps env n mo r mo' evs ->
        exists p', update env n r p p' /\ safe (k r) p' mo' Q
  end.

Definition returns {A} (t : itree node (exc A)) (mo : State.Model)
    (Q : A -> account env -> State.Model -> Prop) :=
  exists a p' mo' evs, tpath (steps env) t mo evs (Ok a) mo' /\ Q a p' mo'.

Lemma sequence_safe {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) p mo P Q :
  safe t p mo P ->
  (forall a p' mo', P a p' mo' -> safe (f a) p' mo' Q) ->
  safe (ebind t f) p mo Q.
Proof.
  intros H K. revert p mo H. induction t as [[|a]|n k IH]; intros p mo [F S].
  - exact (conj F I).
  - exact (K a p mo S).
  - destruct S as (N & All). split; [exact F|]. split; [exact N|].
    intros r next events Step. destruct (All _ _ _ Step) as (p' & U & Rest).
    exists p'. exact (conj U (IH r p' next Rest)).
Qed.

Lemma sequence_returns {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo P Q :
  returns t mo P ->
  (forall a p' mo', P a p' mo' -> returns (f a) mo' Q) ->
  returns (ebind t f) mo Q.
Proof.
  intros (a & p & mid & first & H & R) K.
  destruct (K a p mid R) as (b & p' & last & rest & Next & Post).
  exists b, p', last, (first ++ rest). split; [|exact Post].
  apply tpath_ebind. right. exists first, a, mid, rest. auto.
Qed.
End Services.

Lemma direct_safe {A} (t : itree node (exc A)) p mo Q :
  safe direct t p mo Q -> tsafe nstep nsafe t mo.
Proof.
  revert p mo. induction t as [[|a]|n k IH]; intros p mo H; try exact I.
  destruct H as (_ & N & All). split; [exact N|]. intros r next events Step.
  destruct (All _ _ _ Step) as (p' & _ & Rest). exact (IH r p' next Rest).
Qed.

Lemma shadow_safe budget advance {A} (t : itree node (exc A)) rng allowed mo Q :
  safe (shadow budget advance) t (rng, allowed) mo Q ->
  tsafeA nstepA (nsafeA budget) advance budget rng allowed t mo.
Proof.
  revert rng allowed mo. induction t as [[|a]|n k IH]; intros rng allowed mo [F H];
    split; try exact F; try exact I.
  destruct H as (N & All). split; [exact N|]. intros r next events Step.
  destruct (All _ _ _ Step) as ([fp al] & [U L] & Rest).
  exists fp, al. exact (conj U (conj L (IH r fp al next Rest))).
Qed.
