(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Factor Hooked Ports Resource Target.
Import ListNotations.
Open Scope Z_scope.

Definition guarded (condition bounds setup : Prop) (P : assertion) : assertion.
Proof.
  refine {| support := support P; holds := fun m => condition -> bounds /\ setup /\ holds P m |}.
  intros m n E H C. destruct (H C) as (B & S & Pm). exact (conj B (conj S (local P _ _ E Pm))).
Defined.

Definition positive (k : Z) (P : assertion) : assertion.
Proof.
  refine {| support := support P; holds := fun m => 0 < k -> holds P m |}.
  intros m n E H C. exact (local P _ _ E (H C)).
Defined.

Definition span p n : region := fun x => p <= bv_unsigned x < p + n.

Section Output.
Variable segs : list Segment.
Variable dst cap : Z.

Definition space (junk : list byte) : assertion.
Proof.
  refine {| support := span dst cap; holds := fun m =>
    rw_cells segs m dst [CB (Z.to_nat cap) junk] |}.
  intros m n E D. refine (Target.transfer segs _ _ _ _ _ E D _).
  intros x X. cbn [cells_size csize] in X. rewrite Nat.add_0_r in X. unfold span. lia.
Defined.

Definition prefix (out : list Z) : assertion.
Proof.
  refine {| support := span dst cap; holds := fun m =>
    Z.of_nat (length out) <= cap /\ Forall (fun b => 0 <= b < 256) out /\
    exists junk, rw_cells segs m dst
      [CB (length out) (map (Z_to_bv 8) out); CB (Z.to_nat (cap - Z.of_nat (length out))) junk] |}.
  intros m n E (Bound & Bytes & [junk D]).
  split; [exact Bound|]. split; [exact Bytes|].
  exists junk. refine (Target.transfer segs _ _ _ _ _ E D _).
  intros x X. cbn [cells_size csize] in X. rewrite Nat.add_0_r in X. unfold span. lia.
Defined.

Lemma read out m :
  holds (prefix out) m -> bytes_at segs m dst (map (Z_to_bv 8) out).
Proof.
  intros (_ & _ & [junk [[_ H] _]]).
  exact (proj1 (proj1 (bytes_at_app segs m dst (map (Z_to_bv 8) out) (junk ++ [])) H)).
Qed.
End Output.

Definition pair segs src xs dst cap junk watch_in watch_out :=
  Resource.sep
    (Resource.points_to (Resource.Build_interpretation (seg_rom segs) (fun _ _ => watch_in)) src xs)
    (Resource.Build_resource (space segs dst cap junk) watch_out).

Definition separate {P B D M X : Prop} (f : Factor.factor P (B /\ D /\ M)) (safe : P -> X) :
    Factor.factor P ((X /\ B /\ D) /\ M).
Proof.
  refine {| Factor.rest := Factor.rest f |}. pose proof (Factor.split_iff f). tauto.
Defined.

Ltac extract segs m src xs dst cap junk monitors :=
  let A := constr:(
    (bytes_at segs m src (map (Z_to_bv 8) xs) /\ Forall (fun b => 0 <= b < 256) xs) /\
    rw_cells segs m dst [CB (Z.to_nat cap) junk] /\ monitors) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let f := constr:(ltac:(Factor.gather) : Factor.factor P A) in
    refine (separate (X := apart (Resource.span src xs) (span dst cap)) f _)
  end.

Section Streams.
Context {A P : Type} (bytes : A -> list Z) (capacity : A -> Z).

Record layout := {
  core : Hooked.layout A P;
  segments : list Segment;
  source : Hooked.context core -> Z;
  dest : Hooked.context core -> Z;
  junk : Hooked.context core -> list byte;
  reading : Hooked.context core -> assertion;
  writing : Hooked.context core -> assertion;
  result : Hooked.context core -> Hooked.response core -> list Z;
  split : forall s, let q := Hooked.argument core s in
    Factor.factor (Hooked.valid core s)
      (holds (Resource.footprint (pair segments (source s) (bytes q) (dest s) (capacity q)
         (junk s) (reading s) (writing s))) (Hooked.memory core s));
  stored : forall s r, Hooked.returns core s r ->
    holds (prefix segments (dest s) (capacity (Hooked.argument core s)) (result s r))
      (Hooked.after core r)
}.

Variable M : layout.
Let L := core M.

Definition ports : @Ports.layout A P :=
  Ports.bind L
    {| Ports.supply := fun s => let q := Hooked.argument L s in
         pair (segments M) (source M s) (bytes q) (dest M s) (capacity q) (junk M s)
           (reading M s) (writing M s);
       Ports.receive := fun s r =>
         prefix (segments M) (dest M s) (capacity (Hooked.argument L s)) (result M s r);
       Ports.requirements := split M; Ports.guarantee := stored M;
       Ports.included := fun _ _ _ h => or_intror h |}.

Variable model : A -> P.
Definition contract := Ports.contract ports model.

Theorem call (proof : contract) q (c : Ports.site ports q) (k : Hooked.response L -> Prop) :
  let s := Ports.entry _ _ c in
  (forall r, Hooked.returns L s r ->
    bytes_at (segments M) (Hooked.after L r) (dest M s) (map (Z_to_bv 8) (result M s r)) ->
    holds (Ports.live _ _ c) (Hooked.after L r) -> k r) ->
  Hooked.run L s (model q) k.
Proof.
  intros s K. apply (Ports.call ports model proof q c).
  intros r (Post & _ & Out & Frame).
  exact (K r Post (read (segments M) (dest M s) (capacity (Hooked.argument L s)) _ _ Out) Frame).
Qed.
End Streams.

Ltac resources pre s :=
  let P := eval cbv beta zeta delta [pre] in (pre s) in
  lazymatch goal with
  | |- Factor.factor _ ?Q => change (Factor.factor P Q)
  end.

Ltac buffers_apart :=
  let V := fresh in let x := fresh in let I := fresh in let O := fresh in
  intros V x I O; unfold Resource.span in I; unfold span in O;
  repeat match type of V with _ /\ _ => destruct V as [? V] end;
  match goal with
  | H : forall a : Z, _ <= a < _ -> _ /\ _ |- _ =>
    let F := fresh in
    pose proof (proj2 (H (bv_unsigned x) ltac:(clear - O; lia))) as F;
    clear - I F;
    let rec reject f :=
      first [apply f; lia | apply (proj1 f); lia |
        lazymatch type of f with
        | _ /\ _ => let tail := constr:(proj2 f) in reject tail
        end] in
    reject F
  end.

Ltac initialized :=
  split; [assumption|]; split; [assumption|];
  first [assumption | eexists; eassumption].
