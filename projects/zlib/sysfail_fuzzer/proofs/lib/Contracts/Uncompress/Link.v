(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Export Binding.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Spec Caller Model.

Definition binding E L := paired E (contract L).

Theorem agreement {I : Type} (images : I -> layout) (effects : I -> Prop)
    (links : forall i, binding (effects i) (images i)) q
    (sites : forall i, Caller.site (images i) q) :
  valid q -> exists r, run q r /\ Model.behavior q r /\ forall i, Caller.finishes (sites i) r.
Proof. exact (family images (fun i => logical (links i)) q sites). Qed.
