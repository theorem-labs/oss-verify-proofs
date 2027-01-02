(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.

(* Return a consequence of the initial arguments with a callback's result. *)
Section Rule.
Context {A P : Type} (L : Hooked.layout A P) (fact : Hooked.context L -> Prop).

Definition carry : Hooked.layout A P :=
  {| Hooked.context := Hooked.context L; Hooked.response := Hooked.response L;
     Hooked.argument := Hooked.argument L; Hooked.memory := Hooked.memory L;
     Hooked.scratch := Hooked.scratch L; Hooked.valid := Hooked.valid L;
     Hooked.run := Hooked.run L; Hooked.after := Hooked.after L;
     Hooked.returns := fun s r => fact s /\ Hooked.returns L s r;
     Hooked.mono := Hooked.mono L;
     Hooked.preserve := fun s r H => Hooked.preserve L s r (proj2 H) |}.

Variable model : A -> P.
Lemma lift s :
  fact s -> Hooked.perform L model s (Hooked.returns L s) ->
  Hooked.perform carry model s (Hooked.returns carry s).
Proof. intros H R. exact (Hooked.monotone L model s _ _ R (fun _ X => conj H X)). Qed.

Lemma lower s :
  Hooked.perform carry model s (Hooked.returns carry s) ->
  Hooked.perform L model s (Hooked.returns L s).
Proof. intro R. exact (Hooked.monotone carry model s _ _ R (fun _ X => proj2 X)). Qed.
End Rule.
