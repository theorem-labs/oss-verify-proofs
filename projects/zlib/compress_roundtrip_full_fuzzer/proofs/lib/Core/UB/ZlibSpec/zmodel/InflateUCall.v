(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.spec.zmodel.InflateUCall -- P3 of every size (pc-inflate,           ): the AGREEMENT LEMMA. On every call
    whose counts are below 2^32 (the call invariant's UI / zcall_ok / WCL, the premises of InflateCall.inflate_p_post),
    the never-wrap call HarnessFactsU.inflate_p equals the model's HarnessFacts.inflate_p.

    - [dispatch_agree]: one step, from InflateUArms.rq_dispatch with PR and Qcp read off the model's own step post
      (InflateInvLoop.dispatch_ok: apost);
    - [inf_loop_agree]: the loop, by the same fuel and the call invariant pinv kept by every running step;
    - [inf_leave_p_agree]: the leave, its two counts (in, out) in range by the loop's exit facts (inf_loop_exit);
    - [inflate_p_agree]: the call. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInvW ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU
  Core.UB.ZlibSpec.zmodel.InflateArmsU Core.UB.ZlibSpec.zmodel.HarnessFactsU Core.UB.ZlibSpec.zmodel.InflateUFast
  Core.UB.ZlibSpec.zmodel.InflateUArms.
Local Open Scope Z_scope.


Lemma LRNGq_PRCP : forall NI NO WN TOT0 w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> LRNGq NI NO WN TOT0 w ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.CP w /\ (0 <= is_length
    (w_s w) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.PR w).
Proof.
  intros NI NO WN TOT0 [s c r] HI HO LR. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  unfold CINV, RINV in CI, RI.
  destruct CI as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
  destruct RI as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.CP,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.PR. cbn [w_s w_c w_r].
    split; [lia | intros; lia].
Qed.

Lemma pinv_PR : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.PR w.
Proof.
  intros NI NO WN TOT0 w (B & LR & _). pose proof LR as LR'. destruct w as [s c r].
  apply LRNGq_iff in LR'. destruct LR' as (SR & _).
  apply (LRNGq_PRCP NI NO WN TOT0 (mkW s c r) (proj1 B) (proj2 B) LR). cbn [w_s].
  unfold SRNGq in SR. lia.
Qed.

Lemma apost_Qcp : forall NI NO WN TOT0 w a, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> apost NI NO WN TOT0 w a ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.Qcp a.
Proof.
  intros NI NO WN TOT0 w [u w'|w'|rc w'] HI HO A; cbn [apost
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.Qcp] in *.
  - destruct A as ((_ & LR & _) & _). exact (proj1 (LRNGq_PRCP _ _ _ _ _ HI HO LR)).
  - destruct A as (LR & _). exact (proj1 (LRNGq_PRCP _ _ _ _ _ HI HO LR)).
  - destruct A as (LR & _). exact (proj1 (LRNGq_PRCP _ _ _ _ _ HI HO LR)).
Qed.

Theorem dispatch_agree : forall iv flush NI NO WN TOT0 w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  pinv NI NO WN TOT0 w ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch iv flush w =
    dispatch iv flush w.
Proof.
  intros iv flush NI NO WN TOT0 w HI HO PI.
  assert (A : apost NI NO WN TOT0 w (dispatch iv flush w)) by (eapply dispatch_ok; eassumption).
  exact (proj1
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateUArms.rq_dispatch iv flush
    w (pinv_PR _ _ _ _ w PI) (apost_Qcp _ _ _ _ _ _ HI HO A))).
Qed.

Theorem inf_loop_agree : forall iv flush NI NO WN TOT0 w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  pinv NI NO WN TOT0 w ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.inf_loop iv flush w =
    inf_loop iv flush w.
Proof.
  intros iv flush NI NO WN TOT0 w HI HO PI. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.inf_loop, inf_loop.
  apply (InflateUFast.iterZ_ext_inv (pinv NI NO WN TOT0)); [| | exact PI].
  - intros a Ha. rewrite (dispatch_agree iv flush NI NO WN TOT0 a HI HO Ha). reflexivity.
  - intros a a' Ha E.
    assert (A : apost NI NO WN TOT0 a (dispatch iv flush a)) by (eapply dispatch_ok; eassumption).
    destruct (dispatch iv flush a) as [u w'|w'|rc w']; cbv beta iota in E; [| discriminate E | discriminate E].
    injection E as <-. exact (proj1 A).
Qed.

Lemma leave_tail_agree : forall fl s c r, 0 <= ir_in r - ic_avail_in c < 2 ^ 32 ->
  0 <= ir_out r - ic_avail_out c < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.leave_tail fl s c r =
    leave_tail fl s c r.
Proof.
  intros fl s c r H1 H2. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.leave_tail,
    leave_tail.
  rewrite (wrap32_id (ir_in r - ic_avail_in c)) by lia. rewrite (wrap32_id (ir_out r - ic_avail_out c)) by lia.
  reflexivity.
Qed.

Theorem inf_leave_p_agree : forall NI NO WN TOT0 ans fl w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  LRNGq NI NO WN TOT0 w ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inf_leave_p ans fl w
    = inf_leave_p ans fl w.
Proof.
  intros NI NO WN TOT0 ans fl [s c r] HI HO LR. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  unfold RINV in RI. destruct RI as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inf_leave_p,
    inf_leave_p, RESTORE. cbv zeta.
  cbn [w_s w_c w_r icset_next_out icset_avail_out icset_next_in icset_avail_in ic_avail_in ic_avail_out ic_outbuf
       ic_next_out].
  rewrite (wrap32_id (ir_out r - ir_left r)) by lia.
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[b g]|]] |];
    rewrite ?leave_tail_agree by (cbn [ic_avail_in ic_avail_out icset_next_out icset_avail_out icset_next_in
                                        icset_avail_in]; lia); reflexivity.
Qed.

Theorem inflate_p_agree : forall iv ans s zc fl, UI s -> zcall_ok zc -> WCL s ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p iv ans s zc
    fl = inflate_p iv ans s zc fl.
Proof.
  intros iv ans s zc fl U ZC WC.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p,
    inflate_p. rewrite Hc. reflexivity.
  - assert (EU :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p iv ans s zc
    fl =
                 let '(stop, w) :=
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.inf_loop
                   iv fl (W1M s (icall_of_zcall zc)) in
                 match stop with
                 | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
                 | SLeave =>
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inf_leave_p
                   ans fl w
                 end).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p.
      rewrite Hc. unfold W1M, s_entryM, LOAD, wset_r. cbn.
      destruct (is_mode s =? TYPE); reflexivity. }
    rewrite EU, (inflate_p_W1M iv ans s zc fl Hc).
    pose proof (ui_entry s zc U ZC WC) as PI.
    rewrite (inf_loop_agree iv fl _ _ _ _ _ HNI HNO PI).
    pose proof (inf_loop_exit iv fl _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as X.
    cbv zeta in X. destruct (inf_loop iv fl (W1M s (icall_of_zcall zc))) as [stop w'].
    cbn [fst snd] in X. destruct X as (LR & _).
    destruct stop as [|rc]; [| reflexivity].
    exact (inf_leave_p_agree _ _ _ _ ans fl w' HNI HNO LR).
Qed.
