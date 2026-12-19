(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Mutable.
Open Scope Z_scope.

Definition span (p : word) (n : Z) : region :=
  fun x => bv_unsigned p <= bv_unsigned x < bv_unsigned p + n.

Definition contents (segs : list Segment) (p : word) (bs : list byte) : assertion.
Proof.
  refine {| support := span p (Z.of_nat (length bs));
            holds := fun m => bv_unsigned p + Z.of_nat (length bs) <= 2^64 /\
                              rdn segs m p (length bs) = Some bs |}.
  intros m n E [Bound R]. split; [exact Bound|].
  rewrite <- R. apply PropExec.rdn_ext; assumption.
Defined.

Record layout := {
  image : list Segment;
  call : Type;
  ram : call -> heap;
  dst : call -> word;
  src : call -> word;
  size : call -> Z;
  extra : call -> region;
  guard : call -> list byte -> Prop;
  returned : call -> list byte -> heap -> Prop
}.

Definition filled (ss : list Segment) (d : word) (k : Z) (r : list byte) : assertion.
Proof.
  refine {| support := span d k;
            holds := fun m => k = Z.of_nat (length r) /\
                              holds (contents ss d r) m |}.
  intros m n H [Len R]. split; [exact Len|].
  eapply (local (contents ss d r) m n); [|exact R].
  change (agrees (span d (Z.of_nat (length r))) m n).
  rewrite <- Len. exact H.
Defined.

Definition buffer {Q : Type} (ss : list Segment) (M : machine Q (list byte))
    (target : state M -> word) (count : state M -> Z)
    (cover : forall s x, span (target s) (count s) x -> scratch M s x) :
    @Mutable.layout Q (list byte).
Proof.
  refine {| Mutable.abi := M;
            Mutable.writable := fun s _ => snapshot (span (target s) (count s)) (before M s);
            Mutable.updated := fun s _ => filled ss (target s) (count s) |}.
  - intros s _ x W. exact (cover s x W).
  - intros s _ r x X. exact X.
Defined.

Section Copy.
Variable L : layout.
Definition destination s := span (dst L s) (size L s).
Definition writes s : region := fun x => destination s x \/ extra L s x.
Definition setup s (bs : list byte) :=
  size L s = Z.of_nat (length bs) /\ guard L s bs.

Definition abi : machine (list byte) (list byte) :=
  {| state := call L; before := ram L; scratch := writes; ready := setup;
     borrow := fun s => contents (image L) (src L s);
     returns := returned L |}.

(* A call owns the destination and borrows the source. A copy of length
   zero needs neither region, even when the pointers coincide. *)
Definition resources := buffer (image L) abi (dst L) (size L)
  (fun _ _ W => or_introl W).

Definition fits (bs : list byte) := Z.of_nat (length bs) < 2^64.
Definition contract := Mutable.contract fits eq resources.
Definition usable s bs := setup s bs /\ fits bs /\
  holds (contents (image L) (src L s) bs) (ram L s) /\
  apart (writes s) (span (src L s) (size L s)).

Lemma provide :
  (forall s bs, usable s bs ->
     exists n, returned L s bs n /\ holds (contents (image L) (dst L s) bs) n /\
               modifies (writes s) (ram L s) n) ->
  contract.
Proof.
  intros step s bs Fit Setup _ R D.
  assert (A : apart (writes s) (span (src L s) (size L s))).
  { rewrite (proj1 Setup). exact D. }
  destruct (step s bs (conj Setup (conj Fit (conj R A)))) as (n & Run & Out & Mod).
  exists bs, n. exact (conj eq_refl (conj Run (conj (conj (proj1 Setup) Out) Mod))).
Qed.

Lemma invoke :
  contract -> forall s bs, usable s bs ->
  exists n, returned L s bs n /\ holds (contents (image L) (dst L s) bs) n /\
            holds (contents (image L) (src L s) bs) n.
Proof.
  intros C s bs (Setup & Fit & R & D).
  assert (A : apart (writes s) (support (contents (image L) (src L s) bs))).
  { rewrite (proj1 Setup) in D. exact D. }
  destruct (C s bs Fit Setup (fun _ _ => eq_refl) R A) as (r & n & <- & Run & [_ Out] & Mod).
  exists n. exact (conj Run (conj Out (frame _ _ _ _ A Mod R))).
Qed.
End Copy.
