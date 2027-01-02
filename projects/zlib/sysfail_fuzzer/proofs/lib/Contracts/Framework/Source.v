(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Hooked Ports Factor Resource Conditional.
Open Scope Z_scope.

Definition physical (xs tail : list Z) := match tail with nil => xs | _ => xs ++ tail end.

Section Source.
Context {A P : Type} (contents : A -> list Z) (needed : A -> Prop).

(* Some APIs only dereference their input on a successful mode and size
   check. A terminator may also be part of the physical argument. *)
Record layout := bind {
  abi : Hooked.layout A P;
  enabled : A -> Prop;
  covers : forall q, needed q -> enabled q;
  trailer : list Z;
  address : Hooked.context abi -> Z;
  access : Hooked.context abi -> Resource.interpretation;
  split : forall s, let q := Hooked.argument abi s in
    Factor.factor (Hooked.valid abi s)
      (holds (Resource.footprint (Conditional.require (enabled q)
        (Resource.points_to (access s) (address s) (physical (contents q) trailer))))
        (Hooked.memory abi s))
}.

Variable M : layout.
Let L := abi M.
Definition supplied s :=
  let q := Hooked.argument L s in
  Conditional.require (enabled M q)
    (Resource.points_to (access M s) (address M s) (physical (contents q) (trailer M))).

Definition ports : @Ports.layout A P :=
  Ports.bind L
    {| Ports.supply := supplied; Ports.receive := fun _ _ => emp;
       Ports.requirements := split M; Ports.guarantee := fun _ _ _ => I;
       Ports.included := fun _ _ _ h => False_rect _ h |}.

Variable model : A -> P.
Theorem call (proof : Ports.contract ports model) q (c : Ports.site ports q)
    (k : Hooked.response L -> Prop) :
  let s := Ports.entry _ _ c in
  let F := Ports.live _ _ c in
  apart (Hooked.scratch L s) (support (Resource.payload (supplied s))) ->
  (forall r, Hooked.returns L s r ->
    holds (star (Resource.payload (supplied s)) F) (Hooked.after L r) -> k r) ->
  Hooked.run L s (model q) k.
Proof.
  intros s F D K. apply (Ports.call ports model proof q c).
  intros r (Post & _ & _ & Frame). apply K; [exact Post|].
  destruct (Ports.owns _ _ c) as [[Sep [Read _]] _].
  exact (conj Sep (conj (frame _ _ _ _ D (Hooked.preserve L s r Post) Read) Frame)).
Qed.

Lemma initialized q (c : Ports.site ports q) :
  needed q -> Forall (fun b => 0 <= b < 256) (contents q).
Proof.
  rewrite <- (Ports.same _ _ c). intro H.
  destruct (Ports.owns _ _ c) as [[_ [Read _]] _].
  pose proof (proj2 (Read (covers M _ H))) as B. unfold physical in B.
  destruct (trailer M); [exact B|]. apply Forall_app in B. exact (proj1 B).
Qed.
End Source.

Lemma terminated (xs : list Z) :
  Forall (fun c => 0 < c < 256) xs ->
  Forall (fun c => 0 <= c < 256) (xs ++ (0 :: nil)).
Proof.
  intro H. apply Forall_app. split.
  - eapply Forall_impl; [|exact H]. intros x X. cbn beta in *. lia.
  - constructor; [cbn beta; lia|constructor].
Qed.

Definition derive {P A B : Prop} (f : Factor.factor P A) (imp : A -> B) : Factor.factor P B.
Proof.
  refine {| Factor.rest := Factor.rest f /\ A |}.
  pose proof (Factor.split_iff f). tauto.
Defined.

Lemma end_byte segs m p (xs : list Z) :
  bytes_at segs m p (map (Z_to_bv 8) xs ++ (Z_to_bv 8 0 :: nil)) <->
  bytes_at segs m p (map (Z_to_bv 8) (xs ++ (0 :: nil))).
Proof. rewrite map_app. reflexivity. Qed.

Ltac string_facts xs :=
  let ty := constr:(Forall (fun c => 0 < c < 256) xs) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let h := constr:(ltac:(Factor.select_fact) : Factor.factor P ty) in
    exact (derive h (terminated xs))
  end.

Ltac expose precondition t :=
  cbv zeta;
  lazymatch goal with |- Factor.factor _ ?Y =>
    change (Factor.factor (precondition t) Y)
  end;
  cbv beta iota zeta delta [precondition].

Ltac extract active segs m p xs monitor :=
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    change (Factor.factor P
      ((active -> bytes_at segs m p (map (Z_to_bv 8) xs) /\
         Forall (fun c => 0 <= c < 256) xs) /\ (active -> monitor)));
    Conditional.extract ltac:(fun _ => Factor.gather)
  end.

Ltac cstring segs m p xs monitor :=
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    change (Factor.factor P
      ((True -> bytes_at segs m p (map (Z_to_bv 8) (xs ++ (0 :: nil))) /\
         Forall (fun c => 0 <= c < 256) (xs ++ (0 :: nil))) /\ (True -> monitor)));
    apply Conditional.distribute; apply Conditional.always;
    let raw := constr:(bytes_at segs m p (map (Z_to_bv 8) (xs ++ (0 :: nil)))) in
    let f := constr:(ltac:(first [Factor.select_fact |
      refine (Conditional.iff_resource (end_byte segs m p xs) _); Factor.select_fact]) :
      Factor.factor P raw) in
    let g := constr:(ltac:(cbn [Factor.rest Factor.earlier Factor.later Factor.here Conditional.iff_resource];
                     string_facts xs) :
      Factor.factor (Factor.rest f) (Forall (fun c => 0 <= c < 256) (xs ++ (0 :: nil)))) in
    refine (Factor.pair (Factor.pair f g) _);
    cbn [Factor.rest Factor.earlier Factor.later Factor.here Factor.pair derive Conditional.iff_resource];
    Factor.gather
  end.
