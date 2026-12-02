(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState InflateArms Inflate InflateHead.

Ltac iv_skip f :=
  lazymatch f with
  | arm_HEAD => fail | dispatch => fail | inf_loop => fail
  | harm_HEAD => fail | dispatch_h => fail | inf_loop_h => fail
  | _ => idtac
  end.

Ltac iv16 :=
  repeat match goal with
  | |- context [?f ivar_ref] => iv_skip f; progress change (f ivar_ref) with (f ivar_16)
  end.

Ltac iv16_in H :=
  repeat match type of H with
  | context [?f ivar_ref] => iv_skip f; progress change (f ivar_ref) with (f ivar_16) in H
  end.

Ltac ivref :=
  repeat match goal with
  | |- context [?f ivar_16] => iv_skip f; progress change (f ivar_16) with (f ivar_ref)
  end.



Lemma arm_CODELENS_ivref : forall f w, arm_CODELENS ivar_16 f w = arm_CODELENS ivar_ref f w.
Proof. reflexivity. Qed.
Lemma arm_LENLENS_iv16 : forall f w, arm_LENLENS ivar_ref f w = arm_LENLENS ivar_16 f w.
Proof. reflexivity. Qed.

Ltac ivref_in H :=
  repeat match type of H with
  | context [?f ivar_16] => iv_skip f; progress change (f ivar_16) with (f ivar_ref) in H
  end.
