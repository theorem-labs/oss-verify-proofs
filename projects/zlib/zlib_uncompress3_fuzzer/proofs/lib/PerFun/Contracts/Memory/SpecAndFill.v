(* SPDX-License-Identifier: MIT *)
(* 2 modules, each named after the file that it was; other files name them SpecAndFill.<module>: Spec, Fill. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More Mutable.

Module Spec.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.
Import ProtectedAnd6More.Spatial.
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
End Spec.

Module Fill.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import ProtectedAnd6More.Spatial.
Import SpecAndFill.Spec.
Open Scope Z_scope.

Record input := fill { value : byte; count : nat }.
Definition output q := repeat (value q) (count q).
Definition fits q := Z.of_nat (count q) < 2^64.

Record layout := {
  segments : list Segment;
  call : Type;
  mem : call -> heap;
  target : call -> word;
  length : call -> nat;
  extra : call -> region;
  prepare : call -> input -> Prop;
  returned : call -> list byte -> heap -> Prop
}.

Section Fill.
Variable L : layout.
Definition size s := Z.of_nat (length L s).
Definition writes s : region := fun x => span (target L s) (size s) x \/ extra L s x.
Definition setup s q := length L s = count q /\ prepare L s q.
Definition abi : machine input (list byte) :=
  {| state := call L; before := mem L; scratch := writes; ready := setup;
     borrow := fun _ _ => emp; returns := returned L |}.
Definition resources := buffer (segments L) abi (target L) size (fun _ _ W => or_introl W).
Definition contract := Mutable.contract fits (fun q r => output q = r) resources.

Lemma provide :
  (forall s q, setup s q -> fits q ->
    exists n, returned L s (output q) n /\
              holds (contents (segments L) (target L s) (output q)) n /\
              modifies (writes s) (mem L s) n) ->
  contract.
Proof.
  intros H s q B P _ _ _. destruct (H s q P B) as (n & R & O & M).
  exists (output q), n. split; [reflexivity|]. split; [exact R|].
  split; [split; [|exact O]|exact M].
  change (size s = Z.of_nat (List.length (output q))).
  unfold size, output. rewrite repeat_length, (proj1 P). reflexivity.
Qed.

Lemma invoke : contract -> forall s q, setup s q -> fits q ->
  exists n, returned L s (output q) n /\ holds (contents (segments L) (target L s) (output q)) n.
Proof.
  intros C s q P B.
  destruct (C s q B P (fun _ _ => eq_refl) I) as (r & n & <- & R & [_ O] & _).
  - intros x _ X. contradiction.
  - exists n. exact (conj R O).
Qed.
End Fill.
End Fill.
