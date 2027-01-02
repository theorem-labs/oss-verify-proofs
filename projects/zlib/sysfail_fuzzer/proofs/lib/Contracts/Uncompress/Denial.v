(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Spec.
Import -(notations) ZIface.
Import ListNotations.

(* A failed initialization leaves both lengths at their input values. *)
Definition denied_result q :=
  Build_result (Z_MEM_ERROR, [], capacity q, zlength (source q))
    (gh (tick q) (schedule q) (config q) 1 [ZD (tick q)]).

Theorem first_denial q :
  den (tick q) (schedule q) (config q) 0 = true ->
  run q (denied_result q).
Proof.
  intro Denied. unfold run, InflateHead.uncompress2_hm.
  pose proof (inflateInit2_gh (tick q) (schedule q) (config q)
    0 [] (mkZCall [] 0 zstrm0)) as H.
  unfold gr, ev in H. rewrite Denied in H.
  unfold gh, tk in H. cbn [ticks] in H.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ H). reflexivity.
Qed.
