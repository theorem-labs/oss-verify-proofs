(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmPendP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total.

Lemma allocating {B} n (p : program B) failure success :
  ArmPendP.run_lemmaN n req_fa G0 p failure success -> completes p.
Proof.
  intros H [t m c]. destruct (H t m c) as (x & g & R & M & C & _).
  exists x, g. exact (conj R (conj M C)).
Qed.
