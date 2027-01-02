(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith List.

Section Registry.
Variable op : N -> Prop.
Definition entry := { k : N & op k }.
Definition indices (entries : list entry) := map (@projT1 N op) entries.

Lemma listed entries k : In k (indices entries) -> op k.
Proof.
  induction entries as [|[n proof] tail IH]; cbn; [contradiction|].
  intros [<-|inside]; [exact proof|now apply IH].
Qed.

Definition remaining entries := forall k, (k < 59)%N -> ~ In k (indices entries) -> op k.
Theorem complete entries : remaining entries -> forall k, (k < 59)%N -> op k.
Proof.
  intros rest k bound. destruct (in_dec N.eq_dec k (indices entries)) as [known|unknown].
  - exact (listed entries k known).
  - exact (rest k bound unknown).
Qed.
End Registry.
