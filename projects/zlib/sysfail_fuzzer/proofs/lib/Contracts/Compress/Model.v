(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12 ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec.

Definition behavior (q : request) (r : result) :=
  let g := final r in
  zg_sched32 g = schedule q /\ zg_cfg g = config q /\
  (exists k, zg_tick g = ticks k (tick q) /\ (k <= 5)%nat) /\
  (exists es, allocs_only es /\ Forall req_okT es /\ (nZA es <= 5)%nat /\
    rev (zg_log g) = es ++ frees_of es) /\
  compress_res (output r) /\ compress_shape (capacity q) (output r).

Theorem total q : valid q -> exists r, run q r /\ behavior q r.
Proof.
  intros [[D Bound] B].
  destruct (compress2_run (tick q) (schedule q) (config q) (capacity q) (source q) (level q))
    as (a & g & Run & Sc & Cf & T & es & fr & Alloc & Requests & Count & _ & Log & Ok).
  destruct (Ok D B) as (-> & Bytes & Shape).
  exists (Build_result a g). split.
  - unfold run. rewrite compress2_14_G0. exact Run.
  - exact (conj Sc (conj Cf (conj T (conj
      (ex_intro _ es (conj Alloc (conj Requests (conj Count Log))))
      (conj Bytes (Shape Bound)))))).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
Import -(notations) ZIface Deflate.
Import ListNotations.
Open Scope Z_scope.

Definition denied_result q :=
  Build_result (Z_MEM_ERROR, [], 0)
    (gh (tick q) (schedule q) (config q) 1 [ZD (tick q)]).

Theorem first_denial q :
  di_bad (level q) Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false ->
  den (tick q) (schedule q) (config q) 0 = true ->
  run q (denied_result q).
Proof.
  intros Good Denied. unfold run. rewrite compress2_14_G0.
  unfold compress2_m.
  pose proof (init_fail0 (tick q) (schedule q) (config q)
    (mkZCall [] 0 zstrm0) (level q) [] Good Denied) as H.
  unfold ev in H. rewrite Denied in H.
  unfold gh, tk in H. cbn [ticks] in H.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ H). reflexivity.
Qed.

Lemma valid_level lvl : -1 <= lvl <= 9 ->
  di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false.
Proof.
  intro L. unfold di_bad, di_chk, di_level.
  destruct (Z.eqb_spec lvl Z_DEFAULT_COMPRESSION) as [->|N]; [reflexivity|].
  unfold Z_DEFAULT_COMPRESSION in N.
  assert (Low : (lvl <? 0) = false) by (apply Z.ltb_ge; lia).
  assert (High : (9 <? lvl) = false) by (apply Z.ltb_ge; lia).
  now rewrite Low, High.
Qed.
