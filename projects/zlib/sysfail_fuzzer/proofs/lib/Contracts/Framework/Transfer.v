(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Effect Factor Framing Mutable Resource.

Section Interface.
Context {S : Type}.
Variable memory : S -> heap.
Variable scratch : S -> region.
Variable source : S -> Resource.resource.
Variable target : S -> Resource.resource.
Definition writable s := Resource.payload (target s).
Variable native : S -> Prop.

Definition data s := Resource.payload (source s).
Definition monitor s := Resource.both (Resource.watch (source s)) (Resource.watch (target s)).
Definition inputs s :=
  holds (data s) (memory s) /\ holds (writable s) (memory s) /\ holds (monitor s) (memory s).

Variable extract : forall s, Factor.factor (native s) (inputs s).
Definition setup s := Factor.rest (extract s) /\ holds (monitor s) (memory s).

Lemma split s :
  native s <-> setup s /\ holds (data s) (memory s) /\ holds (writable s) (memory s).
Proof.
  clear scratch. unfold setup. pose proof (Factor.split_iff (extract s)) as E. unfold inputs in E. tauto.
Qed.

Variable covered : forall s x, support (writable s) x -> scratch s x.
Variable safe : forall s, native s -> apart (scratch s) (support (data s)).

Section Callback.
Context {R : Type}.
Variable execute : S -> (R -> Prop) -> Prop.
Variable post : S -> R -> Prop.
Variable after : R -> heap.
Variable produced : S -> R -> assertion.

(* Allocator calls may change the runtime footprint. The payload survives
   by framing. The machine postcondition supplies the new runtime state. *)
Definition effects :=
  forall s F, Factor.rest (extract s) ->
    apart (scratch s) (support (star (data s) F)) ->
    holds (Resource.footprint
      (Resource.sep (target s) (Resource.sep (source s) (Resource.own F)))) (memory s) ->
    execute s (fun r => post s r /\ holds (star (produced s r) (star (data s) F)) (after r)).

Variable mono : Effect.monotone execute.
Lemma lift :
  (forall s r x, support (produced s r) x -> support (writable s) x) ->
  (forall s r, post s r -> holds (produced s r) (after r) /\
    modifies (scratch s) (memory s) (after r)) ->
  (forall s, native s -> execute s (post s)) -> effects.
Proof.
  intros inside keep step s F Conditions Dis [[D [Dst Frame]] [Wt [Ws _]]].
  pose proof (proj2 (split s) (conj (conj Conditions (conj Ws Wt)) (conj (proj1 (proj2 Frame)) Dst))) as P.
  apply (mono s _ _ (step s P)). intros r E. split; [exact E|].
  destruct (keep s r E) as [Written Outside].
  apply Framing.join_holds.
  - intros x X. exact (D x (inside s r x X)).
  - exact Written.
  - exact (frame _ _ _ _ Dis Outside Frame).
Qed.

Lemma lower : effects -> forall s, native s -> execute s (post s).
Proof.
  intros H s P. destruct (proj1 (split s) P) as ([Ready [Ws Wt]] & Src & Dst).
  assert (D : apart (scratch s) (support (star (data s) emp))).
  { apply Framing.join_right; [exact (safe s P)|intros x _ X; contradiction]. }
  refine (mono s _ _ (H s emp Ready D _) (fun r A => proj1 A)).
  - split; [|exact (conj Wt (conj Ws I))]. apply Framing.join_holds.
    + intros x X. exact (D x (covered s x X)).
    + exact Dst.
    + apply Framing.join_holds; [intros x _ X; contradiction|exact Src|exact I].
Qed.
End Callback.

Section Behavior.
Context {Q R : Type}.
Variable extra : S -> Q -> Prop.
Variable result : S -> R -> heap -> Prop.
Variable updated : S -> R -> assertion.
Variable retained : forall s r x, support (updated s r) x -> support (writable s) x.

Definition machine : Spatial.machine Q R :=
  {| state := S; before := memory; Spatial.scratch := scratch;
     ready := fun s q => setup s /\ extra s q;
     borrow := fun s _ => data s; returns := result |}.

Definition layout : @Mutable.layout Q R.
Proof.
  refine {| Mutable.abi := machine; Mutable.writable := fun s _ => writable s;
            Mutable.updated := fun s _ => updated s |}.
  - intros s q. exact (covered s).
  - intros s q r. exact (retained s r).
Defined.

Definition framed s q (P : native s) (Env : extra s q)
    F (Live : holds F (memory s)) (Apart : apart (support (data s)) (support F))
    (Safe : apart (scratch s) (support F)) : Mutable.site layout q.
Proof.
  destruct (proj1 (split s) P) as (A & B & C).
  exact (Framing.framed layout s q (conj A Env) (safe s P) B C F Live Apart Safe).
Defined.

Lemma at_site q (site : Mutable.site layout q) :
  native (Mutable.entry _ _ site) /\ extra (Mutable.entry _ _ site) q.
Proof.
  destruct (Mutable.admissible _ _ site) as [A B].
  destruct (Mutable.owns _ _ site) as [_ [Dst [_ [Src _]]]].
  exact (conj (proj2 (split (Mutable.entry _ _ site)) (conj A (conj Src Dst))) B).
Qed.
End Behavior.
End Interface.
