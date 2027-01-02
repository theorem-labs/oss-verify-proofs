(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Spec.

Definition behavior (q : request) (r : result) :=
  let g := final r in
  zg_sched32 g = schedule q /\ zg_cfg g = config q /\
  (exists k, zg_tick g = ticks k (tick q) /\ (k <= 2)%nat) /\
  (exists es, allocs_only es /\ Forall req_okT es /\ (nZA es <= 2)%nat /\
    rev (zg_log g) = es ++ frees_of es).

Theorem total q : exists r, run q r /\ behavior q r.
Proof.
  destruct (uncompress2_run (tick q) (schedule q) (config q) (capacity q)
    (source q) (ZIface.zlength (source q))) as (a & g & Run & B).
  exists (Build_result a g). exact (conj Run B).
Qed.
