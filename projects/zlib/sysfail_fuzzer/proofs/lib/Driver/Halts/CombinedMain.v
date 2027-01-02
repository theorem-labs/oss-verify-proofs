(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry MainEntryT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import SanitizerModel SanitizerCount CanonicalTraces SanitizerTarget.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images Statements.

Lemma realizes_at_limit T lim : (Shapes.Budgets.Standard.lim_source <= lim)%Z ->
  realizes_main Images.asan_ubsan MainEntry.amain_at T ->
  realizes_start Images.asan_ubsan lim T.
Proof. intros Hlim H. exact (MainEntry.asan_side_srz_lim T lim Hlim H). Qed.

Theorem halts_from_main :
  main_realizes Images.asan_ubsan MainEntry.amain_at ->
  Statements.asan_ubsan_halts /\ Statements.asan_ubsan_halts_counting /\ Statements.asan_ubsan_halts_any_exit.
Proof.
  intros Hmain.
  pose proof (realizes_at_limit traces _ (Z.le_refl _) (realizes_at_main _ _ Hmain)) as Hrun.
  split.
  - exact (noncounting_halts _ _ (matches _) Hrun).
  - exact (counting_and_any_from_traces _ _ (matches _) Hrun).
Qed.

Theorem halts_from_target_main :
  main_realizes Images.asan_ubsan MainEntryT.amain_atT ->
  Statements.asan_ubsan_halts /\ Statements.asan_ubsan_halts_counting /\ Statements.asan_ubsan_halts_any_exit.
Proof.
  intros H. apply target_halts.
  exact (MainEntryT.asan_side_srzT traces (realizes_at_main _ _ H)).
Qed.
