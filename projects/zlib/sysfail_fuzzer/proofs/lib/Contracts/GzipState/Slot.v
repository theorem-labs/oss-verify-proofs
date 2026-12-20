(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource Handle Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Import Spec.

Definition resident segs m p g :=
  holds (Resource.footprint (Resource.Build_resource (fields segs p g) (Handle.checked segs p 248))) m.

(* An opaque driver invariant indexes all the slots together. Keep the
   implication needed to rebuild it when the selected fields are supplied. *)
Definition focus {P A : Prop} (read : P -> A) : Factor.factor P A.
Proof.
  refine {| Factor.rest := A -> P |}.
  split; [intro H; exact (conj (fun _ => H) (read H))|intros [K Own]; exact (K Own)].
Defined.

Lemma written i n g d :
  (i < 16)%N -> dinv (ShadowGzipHandle.store i n g d) ->
  DslState.h_p (DslBytes.nthN i (d_h (ShadowGzipHandle.store i n g d)) DslState.h_empty)
    = Some (ZO_gz g).
Proof.
  intros Hi Valid. pose proof (vw_h_len _ (di_wf _ Valid)) as Len.
  unfold ShadowGzipHandle.store in *. cbn [d_h sd_h] in Len |- *.
  rewrite length_set_nthN in Len.
  rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_same; [reflexivity|lia].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Remember Operation.

Section Site.
Context {A P : Type} (stream : A -> gzst) (abi : Hooked.layout A P).
Variable idx : Hooked.context abi -> N.
Variable addr : Hooked.context abi -> Z.
Variable returned : Hooked.response abi -> gzst.
Definition bounded t := (idx t < 16)%N.

Definition connect segs
    (read : forall t, Hooked.valid abi t ->
      resident segs (Hooked.memory abi t) (addr t) (stream (Hooked.argument abi t)))
    (write : forall t r, bounded t -> Hooked.returns abi t r ->
      resident segs (Hooked.after abi r) (addr t) (returned r)) : Spec.layout stream :=
  Spec.bind stream (Remember.carry abi bounded) segs addr
    (fun t => Handle.checked segs (addr t) 248) returned
    (fun t => focus (read t))
    (fun t r H => proj1 (write t r (proj1 H) (proj2 H))).
End Site.

Ltac inspect_entry H k :=
  hnf in H; repeat lazymatch type of H with
  | _ /\ _ => destruct H as [? H]
  end;
  lazymatch goal with
  | Src : ShadowGzipHandle.source _ _ _ _ _ _ |- _ => k Src
  end.

Ltac bound H := inspect_entry H ltac:(fun Src => exact (proj1 (proj2 Src))).

Ltac from_entry H lookup :=
  inspect_entry H ltac:(fun Src =>
    let B := fresh in let V := fresh in let Sel := fresh in let Addr := fresh in
    destruct Src as (_ & B & _ & _ & V & Sel & Addr); rewrite <- Sel in V;
    eapply lookup; [eassumption | eassumption | exact B | exact V | exact Addr]).

Ltac from_return H ms Bound lookup :=
  hnf in H; cbn [fst snd] in H; Operation.expose_memory H ms;
  lazymatch goal with
  | Inv : dinv _, Ptr : DslBytes.nthN _ _ _ = _ |- _ =>
    eapply lookup; [eassumption | exact Inv | exact Bound | apply written; [exact Bound | exact Inv] | exact Ptr]
  end.
