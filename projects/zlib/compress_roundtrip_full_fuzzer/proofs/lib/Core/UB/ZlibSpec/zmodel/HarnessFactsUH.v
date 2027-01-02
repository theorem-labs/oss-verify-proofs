(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.spec.zmodel.HarnessFactsUH -- P5 of every size (pc-inflate,           ): HarnessFacts.inf_leave_hz for the
    U-model, under the same name, so a twin that Imports this after HarnessFacts / HarnessFactsU reads the U leave
    (InflateU.inf_leave, whose updatewindow is the live one) as the pure HarnessFactsU.inf_leave_p. Proved from the live
    HarnessFacts.updatewindow_hz. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.HarnessFactsU.
Import ListNotations.
Local Open Scope Z_scope.


(* The model leave matches its state on the checksum test before it applies the state, the pure form after it, so
   the two sides meet only once that closed test is split. *)
Ltac ckif := first [ reflexivity
                   | match goal with |- context [if ?b then _ else _] => destruct b; ckif end ].

Lemma inf_leave_hz : forall o n log bad flush w,
  InflateU.inf_leave hz_hooks flush w (mkHS o n log bad)
  = let '(res, asked) := HarnessFactsU.inf_leave_p (hans o n) flush w in MRet (res, hstep o n log bad asked).
Proof.
  intros o n log bad flush w.
  unfold InflateU.inf_leave, HarnessFactsU.inf_leave_p, leave_need. cbv zeta.
  destruct (negb (is_wsize (w_s (RESTORE w)) =? 0) || _) eqn:E.
  - unfold sbind. cbv beta. rewrite updatewindow_hz.
    destruct (is_window_blk (w_s (RESTORE w))) eqn:B.
    + cbn [mbind fst snd]. unfold sret, hstep, HarnessFactsU.leave_tail. cbv zeta. ckif.
    + unfold hans, hstep. destruct (hgrant o n); cbn [mbind fst snd]; unfold sret, HarnessFactsU.leave_tail; cbv zeta;
      ckif.
  - unfold sbind, sret, hstep, HarnessFactsU.leave_tail. cbv beta zeta. cbn [mbind fst snd]. ckif.
Qed.
