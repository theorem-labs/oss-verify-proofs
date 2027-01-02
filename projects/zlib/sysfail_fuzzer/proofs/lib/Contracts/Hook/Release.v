(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmGrowW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total.

Lemma releasing {B} (p : program B) post :
  ArmGrowW.run_lemmaF req_fa G0 p post -> completes p.
Proof.
  intros H [t m c]. destruct (H t m c) as (x & g & f & R & M & C & _).
  exists x, g. exact (conj R (conj M C)).
Qed.
