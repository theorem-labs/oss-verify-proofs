(* SPDX-License-Identifier: MIT *)
(** * NoCkExit — under NoCkFail the harness never takes its failed-check exit

    The issued compress_fuzzer binaries are built without harness patch 02: a failed check calls __assert_fail
    and aborts.  The asan and both proofs reach that path only through their [fuzz_one_exit] contracts, whose
    premise is [harness_exit payload = Some msg].  [harness_exit] is [harness_exitC the_zapiC] and
    [the_zapiC] is [ZApiInstC.zinstC], so the premise means [harness_outC zinstC payload = HC_exit k], which
    [NoCkFail] (the round-trip fact; projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/HaltsFO.v assumes it too) forbids. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApiC ZHarnessC ZInstC Canon TargetSafeR.

Lemma harness_exit_never : NoCkFail -> forall payload msg, harness_exit payload = Some msg -> False.
Proof.
  intros NC payload msg H. unfold harness_exit, harness_exitC in H.
  destruct (harness_outC the_zapiC payload) eqn:E; try discriminate H.
  exact (NC payload _ E).
Qed.
