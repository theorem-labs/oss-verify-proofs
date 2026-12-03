(** * UB.spec.zmodel.HarnessFactsUH -- P5 of every size (pc-inflate,           ): HarnessFacts.inf_leave_hz for the
    U-model, under the same name, so a twin that Imports this after HarnessFacts / HarnessFactsU reads the U leave
    (InflateU.inf_leave, whose updatewindow is the live one) as the pure HarnessFactsU.inf_leave_p. Proved from the live
    HarnessFacts.updatewindow_hz. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate HarnessKit HarnessFacts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module IU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU expanded *)
(* kitfix4 alias stage: Module HU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU expanded *)

(* The model leave matches its state on the checksum test before it applies the state, the pure form after it, so
   the two sides meet only once that closed test is split. *)
Ltac ckif := first [ reflexivity
                   | match goal with |- context [if ?b then _ else _] => destruct b; ckif end ].

Lemma inf_leave_hz : forall o n log bad flush w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.inf_leave hz_hooks flush w (mkHS o n log bad)
  = let '(res, asked) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.inf_leave_p (hans o n) flush w in MRet (res, hstep o n log bad asked).
Proof.
  intros o n log bad flush w.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.inf_leave, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.inf_leave_p, leave_need. cbv zeta.
  destruct (negb (is_wsize (w_s (RESTORE w)) =? 0) || _) eqn:E.
  - unfold sbind. cbv beta. rewrite updatewindow_hz.
    destruct (is_window_blk (w_s (RESTORE w))) eqn:B.
    + cbn [mbind fst snd]. unfold sret, hstep, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.leave_tail. cbv zeta. ckif.
    + unfold hans, hstep. destruct (hgrant o n); cbn [mbind fst snd]; unfold sret, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.leave_tail; cbv zeta; ckif.
  - unfold sbind, sret, hstep, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.leave_tail. cbv beta zeta. cbn [mbind fst snd]. ckif.
Qed.
