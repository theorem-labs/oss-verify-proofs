(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Import Spec Fields.
Local Open Scope Z_scope.

(* Direct output replaces have and next. The bytes for mode and size
   still agree with the representation before those two stores. *)
Lemma restore segs m n p g :
  (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) ->
    n x = m x) ->
  holds (fields segs p (gz_set_have 0 g)) m ->
  holds (fields segs p g) n.
Proof.
  intros Agree Own. eapply local; [|exact Own].
  intros x [H|H]; apply Agree.
  - change (p + 40 <= bv_unsigned x < p + 40 + 4) in H. lia.
  - change (p + 24 <= bv_unsigned x < p + 24 + 4) in H. lia.
Qed.

Ltac recover changed alias rep :=
  match goal with
  | H : context [changed] |- _ =>
    let rec get h :=
      lazymatch type of h with
      | ?P /\ ?Q =>
        lazymatch P with
        | context [changed] => let A := fresh in destruct h as [A _]; get A
        | _ => let A := fresh in destruct h as [_ A]; get A
        end
      | _ =>
        let K := fresh in let A := fresh in
        unfold changed in h; destruct h as [? [K [_ [_ A]]]];
        unfold alias in K; eapply restore; [exact A | Fields.returned rep K]
      end in get H
  end.
