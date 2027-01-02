(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Hooked.

Section Guard.
Context {A Program : Type} (L : layout A Program) (extra : context L -> Prop).

Definition restrict : layout A Program :=
  {| context := context L; response := response L; argument := argument L;
     memory := memory L; scratch := scratch L;
     valid := fun s => extra s /\ valid L s;
     run := run L; returns := returns L; after := after L;
     mono := mono L; preserve := preserve L |}.

Lemma strengthen model : contract L model -> contract restrict model.
Proof.
  intros H. apply lift. intros t [_ Ht]. exact (lower L model H t Ht).
Qed.

Lemma guarded model :
  (forall t, extra t -> valid L t -> perform L model t (returns L t)) ->
  contract restrict model.
Proof. intros H. apply lift. intros t [G V]. exact (H t G V). Qed.
End Guard.
