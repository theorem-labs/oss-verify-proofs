(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (d) prep: what a call does not read of its window answer.
   - W5's call: when it does not ask (ans = None asks nothing), every answer gives the same result
     (inflate_p_irrel), and the ask bit never depends on the answer (inflate_p_ask_irrel);
   - a held window is never asked for (z_held_noask): the loop keeps the window's presence (spec/zmodel's LRNGq,
     window length WN fixed, WN = 0 iff no window, at the entry and at the leave). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrCheck Core.M0J.TrLoopI Core.M0J.TrLoopJ Core.M0J.TrLeave
  Core.M0J.TrCall.
Open Scope Z_scope.

Lemma leave_res_irrel : forall ans flush w, snd (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res None flush w) = false ->
  ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush w = ubsan_halts.W5P.P.Z_infl_top_pure.leave_res None flush w.
Proof.
  intros ans flush [s c r] H. unfold ubsan_halts.W5P.P.Z_infl_top_pure.leave_res in *. cbv zeta in *. cbn
    [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r] in *.
  destruct (ubsan_halts.Z.RefInflate_runA.lv_cond flush (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r); [| reflexivity].
  destruct (ubsan_halts.Z.RefInflate_runA.lv_pre_fields (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r) as (F1 & F2 & F3 & _).
  unfold ubsan_halts.Z.RefInflateRel.uw_pure, ubsan_halts.W5P.P.Z_infl_top_pure.no_window in *. rewrite F3 in *.
  destruct (ubsan_halts.Z.InflateState.is_window_blk (ubsan_halts.Z.RefInflate_runA.s_rest s r)); [reflexivity |].
  cbv beta iota in H. cbn [snd] in H. discriminate H.
Qed.

Lemma leave_res_ask_irrel : forall ans flush w, snd (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush w) = snd
  (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res None flush w).
Proof.
  intros ans flush [s c r]. unfold ubsan_halts.W5P.P.Z_infl_top_pure.leave_res. cbv zeta. cbn
    [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r].
  destruct (ubsan_halts.Z.RefInflate_runA.lv_cond flush (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r); [| reflexivity].
  unfold ubsan_halts.Z.RefInflateRel.uw_pure. destruct (ubsan_halts.Z.InflateState.is_window_blk (fst
    (ubsan_halts.Z.RefInflate_runA.lv_pre (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r))); [reflexivity|].
  destruct ans as [[b g]|]; reflexivity.
Qed.

Lemma inflate_p_irrel : forall ans s zc fl, ubsan_halts.Z.Inflate.inflateStateCheck s = false ->
  snd (ubsan_halts.Z.HarnessSmall.inflate_p None s zc fl) = false -> ubsan_halts.Z.HarnessSmall.inflate_p ans s zc fl =
    ubsan_halts.Z.HarnessSmall.inflate_p None s zc fl.
Proof.
  intros ans s zc fl Hc H. rewrite !(ubsan_halts.W5P.P.Z_infl_top_pure.inflate_p_shape _ s zc fl Hc) in *.
  destruct (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref fl (ubsan_halts.Z.RefInflate_runA.W0
    s zc)) as [stop w']. destruct stop as [|rc]; [| reflexivity].
  exact (leave_res_irrel ans fl w' H).
Qed.

Lemma inflate_p_ask_irrel : forall ans s zc fl, ubsan_halts.Z.Inflate.inflateStateCheck s = false ->
  snd (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc fl) = snd (ubsan_halts.Z.HarnessSmall.inflate_p None s zc fl).
Proof.
  intros ans s zc fl Hc. rewrite !(ubsan_halts.W5P.P.Z_infl_top_pure.inflate_p_shape _ s zc fl Hc).
  destruct (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref fl (ubsan_halts.Z.RefInflate_runA.W0
    s zc)) as [stop w']. destruct stop as [|rc]; [| reflexivity].
  exact (leave_res_ask_irrel ans fl w').
Qed.

(** LRNGq's window clause, on the Z/ record *)
Lemma lrng_win : forall NI NO WN TOT0 w, ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0
  (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW w)) ->
  (WN = 0 <-> ubsan_halts.Z.InflateState.is_window_blk (ubsan_halts.Z.InflateState.w_s w) = None).
Proof.
  intros NI NO WN TOT0 w H. unfold ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq in H. cbv zeta in H. destruct H as (_ &
    _ & _ & _ & _ & H6 & _). exact H6.
Qed.

Theorem z_held_noask : forall ans s zc fl, CPRE s zc -> ubsan_halts.Z.InflateState.is_window_blk s <> None ->
  snd (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc fl) = false.
Proof.
  intros ans s zc fl (HI & HZ & HU & HZC & HN4 & HWC) HWb.
  pose proof (ubsan_halts.Z.RefInflateSafeS2.INV_check s HI) as Hc.
  rewrite (ubsan_halts.W5P.P.Z_infl_top_pure.inflate_p_shape ans s zc fl Hc).
  pose proof HZ as (Hao & Hlen & _). pose proof (ubsan_halts.Z.ZIface.zlength_nonneg (ubsan_halts.Z.ZIface.zc_input zc))
    as LN.
  destruct (Z.eq_dec (ubsan_halts.Z.InflateState.is_mode s) ubsan_halts.Z.InflateState.MEM) as [EM|NM].
  - assert (EW : ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s (ubsan_halts.Z.RefInflate_runA.W0 s
    zc)) = ubsan_halts.Z.InflateState.MEM).
    { unfold ubsan_halts.Z.RefInflate_runA.W0, ubsan_halts.Z.RefInflate_runA.s_entry. cbn
      [ubsan_halts.Z.InflateState.w_s]. rewrite EM. exact EM. }
    rewrite (ubsan_halts.Z.RefInflateEqS.inf_loop_MEM fl (ubsan_halts.Z.RefInflate_runA.W0 s zc) EW) by (cbn
      [ubsan_halts.Z.RefInflate_runA.W0 ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.icall_of_zcall
      ubsan_halts.Z.InflateState.ic_avail_in ubsan_halts.Z.InflateState.ic_avail_out]; lia).
    reflexivity.
  - set (NI := ubsan_halts.Z.ZIface.zlength (ubsan_halts.Z.ZIface.zc_input zc) + 4). set (NO :=
    ubsan_halts.Z.ZIface.zc_avail_out zc).
    set (WN := ubsan_halts.Z.ZIface.arr_len (ubsan_halts.Z.InflateState.is_window s)). set (TOT0 :=
      ubsan_halts.Z.ZIface.zs_total_out (ubsan_halts.Z.ZIface.zc_strm zc)).
    assert (NI32 : 0 <= NI < 2 ^ 32) by (unfold NI; lia).
    assert (NO32 : 0 <= NO < 2 ^ 32) by (unfold NO; lia).
    assert (HP : Core.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW
      (ubsan_halts.Z.RefInflate_runA.W0 s zc)))).
    { pose proof (InfcCall.entryc (trIS s) (trZC zc) HU HZC HN4 HWC) as P. rewrite W1M_W0 in P. exact P. }
    assert (HJ : JB NI NO WN TOT0 (ubsan_halts.Z.ZIface.zc_avail_out zc) (ubsan_halts.Z.ZIface.zs_total_out
      (ubsan_halts.Z.ZIface.zc_strm zc)) (ubsan_halts.Z.RefInflate_runA.W0 s zc)).
    { split; [| split].
      - exact (proj1 (ubsan_halts.Z.RefInflateEqS.WINV_entry' s zc HI HZ)).
      - exact HP.
      - unfold ubsan_halts.Z.RefInflateEqB.BK, ubsan_halts.Z.RefInflateEqB.caseA. cbn [ubsan_halts.Z.RefInflate_runA.W0
        ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r
        ubsan_halts.Z.InflateState.icall_of_zcall ubsan_halts.Z.InflateState.ic_outbuf
        ubsan_halts.Z.InflateState.ic_total_out ubsan_halts.Z.InflateState.ir_out].
        unfold ubsan_halts.Z.ZIface.arr_make. rewrite ubsan_halts.Z.ZIface.arr_len_init. split; [reflexivity|].
        assert (NS : ubsan_halts.Z.InflateState.is_mode s <> ubsan_halts.Z.InflateState.SYNC) by (intros ES; destruct HI
          as (_ & _ & HMf); rewrite ES in HMf; exact HMf).
        unfold ubsan_halts.Z.RefInflate_runA.s_entry. destruct (Z.eqb_spec (ubsan_halts.Z.InflateState.is_mode s)
          ubsan_halts.Z.InflateState.TYPE) as [ET|ET]; cbn [ubsan_halts.Z.InflateState.is_mode
          ubsan_halts.Z.InflateState.iset_mode].
        + split; [unfold ubsan_halts.Z.InflateState.TYPEDO, ubsan_halts.Z.InflateState.MEM; lia|]. split; [unfold
          ubsan_halts.Z.InflateState.TYPEDO, ubsan_halts.Z.InflateState.SYNC; lia|]. left; split; reflexivity.
        + split; [exact NM|]. split; [exact NS|]. left; split; reflexivity. }
    assert (W0n : WN <> 0).
    { intros E0. apply HWb. pose proof (lrng_win NI NO WN TOT0 (ubsan_halts.Z.RefInflate_runA.W0 s zc) (proj1 (proj2
      HP))) as [X _].
      specialize (X E0). unfold ubsan_halts.Z.RefInflate_runA.W0, ubsan_halts.Z.RefInflate_runA.s_entry in X. cbn
        [ubsan_halts.Z.InflateState.w_s] in X.
      destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE); exact X. }
    pose proof (inf_loop_JL fl NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as PL.
    destruct (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref fl
      (ubsan_halts.Z.RefInflate_runA.W0 s zc)) as [stop [s1 c1 r1]].
    cbn [fst snd] in PL. destruct stop as [|rc]; [| reflexivity].
    destruct PL as (_ & _ & HL1 & _).
    assert (Wn1 : ubsan_halts.Z.InflateState.is_window_blk s1 <> None).
    { intros E1. apply W0n. exact (proj2 (lrng_win NI NO WN TOT0 (ubsan_halts.Z.InflateState.mkW s1 c1 r1) HL1) E1). }
    rewrite leave_res_ask_irrel. unfold ubsan_halts.W5P.P.Z_infl_top_pure.leave_res. cbv zeta. cbn
      [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r].
    destruct (ubsan_halts.Z.RefInflate_runA.lv_cond fl (ubsan_halts.Z.RefInflate_runA.s_rest s1 r1)
      (ubsan_halts.Z.RefInflate_runA.c_rest c1 r1) r1); [| reflexivity].
    destruct (ubsan_halts.Z.RefInflate_runA.lv_pre_fields (ubsan_halts.Z.RefInflate_runA.s_rest s1 r1)
      (ubsan_halts.Z.RefInflate_runA.c_rest c1 r1) r1) as (F1 & F2 & F3 & _).
    unfold ubsan_halts.Z.RefInflateRel.uw_pure, ubsan_halts.W5P.P.Z_infl_top_pure.no_window. rewrite F3.
    change (ubsan_halts.Z.InflateState.is_window_blk (ubsan_halts.Z.RefInflate_runA.s_rest s1 r1)) with
      (ubsan_halts.Z.InflateState.is_window_blk s1).
    destruct (ubsan_halts.Z.InflateState.is_window_blk s1); [reflexivity | exfalso; apply Wn1; reflexivity].
Qed.
