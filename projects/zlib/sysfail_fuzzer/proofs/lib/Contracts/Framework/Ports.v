(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Operation Hooked Resource Factor Framing.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics State.

Section Ports.
Context {A P : Type}.

(* An exchange describes the resources supplied and recovered by a caller.
   The frame may share read-only runtime data with the arguments. *)
Record exchange (L : Hooked.layout A P) := {
  supply : Hooked.context L -> Resource.resource;
  receive : Hooked.context L -> Hooked.response L -> assertion;
  requirements : forall s, Factor.factor (Hooked.valid L s)
    (holds (Resource.footprint (supply s)) (Hooked.memory L s));
  guarantee : forall s r, Hooked.returns L s r ->
    holds (receive s r) (Hooked.after L r);
  included : forall s r x, support (receive s r) x -> support (Resource.payload (supply s)) x
}.
Arguments supply {_} _ _.
Arguments receive {_} _ _ _.
Arguments requirements {_} _ _.

Record layout := bind {
  machine : Hooked.layout A P;
  resources : exchange machine
}.

Variable M : layout.
Let L := machine M.
Let E := resources M.
Variable model : A -> P.

Definition finished s F r := Hooked.returns L s r /\
  holds (star (receive E s r) F) (Hooked.after L r).

Definition contract := forall s F,
  Factor.rest (requirements E s) ->
  apart (Hooked.scratch L s) (support F) ->
  holds (Resource.footprint (Resource.sep (supply E s) (Resource.own F))) (Hooked.memory L s) ->
  Hooked.perform L model s (finished s F).

Theorem lift :
  (forall s, Hooked.valid L s -> Hooked.perform L model s (Hooked.returns L s)) -> contract.
Proof.
  intros Run s F Setup Dis Holds.
  destruct (proj1 (Resource.combine _ _ _) Holds) as (D & Buf & Frame & _).
  pose proof (proj2 (Factor.split_iff (requirements E s)) (conj Setup Buf)) as V.
  apply (Hooked.monotone L model s _ _ (Run s V)).
  intros r H. split; [exact H|]. apply Framing.join_holds.
  - intros x X. exact (D x (included L E s r x X)).
  - exact (guarantee L E s r H).
  - exact (frame _ _ _ _ Dis (Hooked.preserve L s r H) Frame).
Qed.

Theorem lower : contract ->
  forall s, Hooked.valid L s -> Hooked.perform L model s (Hooked.returns L s).
Proof.
  intros C s V.
  destruct (proj1 (Factor.split_iff (requirements E s)) V) as [Setup Buf].
  refine (Hooked.monotone L model s _ _ (C s emp Setup (fun _ _ h => h) _) (fun _ H => proj1 H)).
  apply (proj2 (Resource.combine _ _ _)). exact (conj (fun _ _ h => h) (conj Buf (conj I I))).
Qed.

Definition framed (C : contract) : Hooked.contract L model :=
  Hooked.lift L model (lower C).

Record site (arg : A) := {
  entry : Hooked.context L;
  live : assertion;
  same : Hooked.argument L entry = arg;
  setup : Factor.rest (requirements E entry);
  disjoint : apart (Hooked.scratch L entry) (support live);
  owns : holds (Resource.footprint (Resource.sep (supply E entry) (Resource.own live)))
    (Hooked.memory L entry)
}.

Lemma call (C : contract) arg (c : site arg) (k : Hooked.response L -> Prop) :
  (forall r, finished (entry arg c) (live arg c) r -> k r) ->
  Hooked.run L (entry arg c) (model arg) k.
Proof.
  destruct c as [s F Eq Setup Dis Own]. subst arg.
  exact (Hooked.monotone L model s _ k (C s F Setup Dis Own)).
Qed.
End Ports.

Theorem shared {A P I} (model : A -> P) (images : I -> @layout A P)
    (proofs : forall i, contract (images i) model)
    arg (sites : forall i, site (images i) arg) i :
  let M := images i in let s := sites i in
  Hooked.run (machine M) (entry M arg s) (model arg)
    (finished M (entry M arg s) (live M arg s)).
Proof.
  apply (call _ _ (proofs i) arg (sites i)). intros r H. exact H.
Qed.

(* A deterministic operation has no callback program to interpret. *)
Definition operation {A B} (L : Operation.layout A B) (model : A -> B) :
    Hooked.layout A B :=
  {| Hooked.context := Operation.context L; Hooked.response := machine_state;
     Hooked.argument := Operation.argument L; Hooked.memory := Operation.memory L;
     Hooked.scratch := Operation.scratch L; Hooked.valid := Operation.valid L;
     Hooked.run := fun s _ => Operation.run L s;
     Hooked.returns := fun s => Operation.returns L s (model (Operation.argument L s));
     Hooked.after := ms_mem; Hooked.mono := fun s _ => Operation.mono L s;
     Hooked.preserve := fun s => Operation.preserve L s (model (Operation.argument L s)) |}.
