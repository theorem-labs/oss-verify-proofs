(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Hooked.

Section Reindex.
Context {A Program S : Type} (L : layout A Program)
  (encode : S -> context L) (ready_at : S -> Prop).

(* The entry convention supplies its own argument representation. The
   execution and frame are those of the encoded machine context. *)
Definition reindex : layout A Program :=
  {| context := S; response := response L;
     argument := fun s => argument L (encode s);
     memory := fun s => memory L (encode s);
     scratch := fun s => scratch L (encode s);
     valid := ready_at;
     run := fun s => run L (encode s);
     returns := fun s => returns L (encode s);
     after := after L;
     mono := fun s => mono L (encode s);
     preserve := fun s => preserve L (encode s) |}.

Lemma transport model :
  (forall s, ready_at s -> valid L (encode s)) ->
  contract L model -> contract reindex model.
Proof.
  intros V H. apply lift. intros s P. exact (lower L model H _ (V s P)).
Qed.
End Reindex.
