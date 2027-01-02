(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Resource Hooked Ports Channel Factor Guard.
Import ListNotations.
Open Scope Z_scope.

Section Destination.
Variable segs : list Segment.
Variable p n : Z.

Definition room : assertion.
Proof.
  refine {| support := Channel.span p n;
            holds := fun m => exists junk, rw_cells segs m p [CB (Z.to_nat n) junk] |}.
  intros m m' E [junk D]. exists junk. exact (local (Channel.space segs p n junk) m m' E D).
Defined.

(* Clip the observation to the part of the buffer the caller supplied.
   The public read entry does not assume a bound on the model's output. *)
Definition prefix (xs : list Z) := firstn (Z.to_nat n) xs.
Definition published (out : option (list Z)) : assertion.
Proof.
  refine {| support := Channel.span p n; holds := fun m => match out with
    | None => True
    | Some xs => bytes_at segs m p (map (Z_to_bv 8) (prefix xs))
    end |}.
  destruct out as [xs|]; [|intros; exact I].
  intros m m' E H. eapply (DrvAgree.bytes_at_magree segs (fun i => p <= i < p+n) m m').
  - intros i I S. assert (Eq : m' (wa i) = m (wa i)).
    { apply E. unfold Channel.span. rewrite wa_unsigned by lia. exact S. }
    split; [exact Eq|]. unfold wview. rewrite Eq. auto.
  - exact H.
  - unfold prefix. rewrite length_map, firstn_length. intros i I. lia.
Defined.

Lemma clip m xs : bytes_at segs m p (map (Z_to_bv 8) xs) ->
  holds (published (Some xs)) m.
Proof.
  intro H. change (bytes_at segs m p (map (Z_to_bv 8) (prefix xs))).
  rewrite <- (firstn_skipn (Z.to_nat n) xs) in H. rewrite map_app in H.
  apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma unpack m xs :
  rw_cells segs m p [CB (length xs) (map (Z_to_bv 8) xs)] ->
  bytes_at segs m p (map (Z_to_bv 8) xs).
Proof.
  intros [[_ H] _]. exact (proj1 (proj1 (bytes_at_app segs m p (map (Z_to_bv 8) xs) []) H)).
Qed.
End Destination.

Section Output.
Context {A P B : Type} (observe : A -> B -> option (list Z)).
Record layout := bind {
  abi : Hooked.layout A P;
  image : list Segment;
  address : Hooked.context abi -> Z;
  capacity : Hooked.context abi -> Z;
  offered : Hooked.context abi -> Resource.resource;
  result : Hooked.response abi -> B;
  split : forall s, Factor.factor (Hooked.valid abi s)
    (holds (Resource.footprint (offered s)) (Hooked.memory abi s));
  covers : forall s x, Channel.span (address s) (capacity s) x ->
    support (Resource.payload (offered s)) x;
  stores : forall s r, Hooked.returns abi s r ->
    holds (published image (address s) (capacity s)
      (observe (Hooked.argument abi s) (result r))) (Hooked.after abi r)
}.

Variable L : layout.
Let M := abi L.
Definition ports : @Ports.layout A P :=
  Ports.bind M {| Ports.supply := offered L;
    Ports.receive := fun s r => published (image L) (address L s) (capacity L s)
      (observe (Hooked.argument M s) (result L r));
    Ports.requirements := split L; Ports.guarantee := stores L;
    Ports.included := fun s _ => covers L s |}.

Definition restrict (extra : Hooked.context M -> Prop) : layout :=
  bind (Guard.restrict M extra) (image L) (address L) (capacity L) (offered L) (result L)
    (fun s => Factor.earlier (extra s) (split L s)) (covers L) (stores L).

Theorem call (model : A -> P) (run : Ports.contract ports model)
    q (c : Ports.site ports q) (k : Hooked.response M -> Prop) :
  let s := Ports.entry _ _ c in
  (forall r, Hooked.returns M s r ->
    holds (star (published (image L) (address L s) (capacity L s) (observe q (result L r)))
      (Ports.live _ _ c)) (Hooked.after M r) -> k r) ->
  Hooked.run M s (model q) k.
Proof.
  intros s K. apply (Ports.call ports model run q c). intros r [H D].
  apply K; [exact H|]. rewrite <- (f_equal (fun q => observe q (result L r)) (Ports.same _ _ c)). exact D.
Qed.
End Output.

Ltac resources segs m p n monitor :=
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    change (Factor.factor P ((exists j, rw_cells segs m p [CB (Z.to_nat n) j]) /\ monitor));
    Factor.gather
  end.

Lemma take segs m p xs k :
  bytes_at segs m p (map (Z_to_bv 8) xs) ->
  bytes_at segs m p (map (Z_to_bv 8) (firstn k xs)).
Proof.
  intro H. rewrite <- (firstn_skipn k xs) in H. rewrite map_app in H.
  apply bytes_at_app in H. exact (proj1 H).
Qed.
