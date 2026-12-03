(* unit-d           , M0 inflate / route (A) phase (d) prep: what a call does not read of its window answer.
   - W5's call: when it does not ask (ans = None asks nothing), every answer gives the same result
     (inflate_p_irrel), and the ask bit never depends on the answer (inflate_p_ask_irrel);
   - a held window is never asked for (z_held_noask): the loop keeps the window's presence (spec/zmodel's LRNGq,
     window length WN fixed, WN = 0 iff no window, at the entry and at the leave). *)

From Stdlib Require Import ZArith List Bool Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCheck OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoopI
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoopJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCall.
Open Scope Z_scope.

Lemma leave_res_irrel : forall ans flush w, snd (WT.leave_res None flush w) = false ->
  WT.leave_res ans flush w = WT.leave_res None flush w.
Proof.
  intros ans flush [s c r] H. unfold WT.leave_res in *. cbv zeta in *. cbn [ZS.w_s ZS.w_c ZS.w_r] in *.
  destruct (RA.lv_cond flush (RA.s_rest s r) (RA.c_rest c r) r); [| reflexivity].
  destruct (RA.lv_pre_fields (RA.s_rest s r) (RA.c_rest c r) r) as (F1 & F2 & F3 & _).
  unfold RR.uw_pure, WT.no_window in *. rewrite F3 in *.
  destruct (ZS.is_window_blk (RA.s_rest s r)); [reflexivity |].
  cbv beta iota in H. cbn [snd] in H. discriminate H.
Qed.

Lemma leave_res_ask_irrel : forall ans flush w, snd (WT.leave_res ans flush w) = snd (WT.leave_res None flush w).
Proof.
  intros ans flush [s c r]. unfold WT.leave_res. cbv zeta. cbn [ZS.w_s ZS.w_c ZS.w_r].
  destruct (RA.lv_cond flush (RA.s_rest s r) (RA.c_rest c r) r); [| reflexivity].
  unfold RR.uw_pure. destruct (ZS.is_window_blk (fst (RA.lv_pre (RA.s_rest s r) (RA.c_rest c r) r))); [reflexivity|].
  destruct ans as [[b g]|]; reflexivity.
Qed.

Lemma inflate_p_irrel : forall ans s zc fl, ZIn.inflateStateCheck s = false ->
  snd (ZH.inflate_p None s zc fl) = false -> ZH.inflate_p ans s zc fl = ZH.inflate_p None s zc fl.
Proof.
  intros ans s zc fl Hc H. rewrite !(WT.inflate_p_shape _ s zc fl Hc) in *.
  destruct (ZA.inf_loop ZS.ivar_ref fl (RA.W0 s zc)) as [stop w']. destruct stop as [|rc]; [| reflexivity].
  exact (leave_res_irrel ans fl w' H).
Qed.

Lemma inflate_p_ask_irrel : forall ans s zc fl, ZIn.inflateStateCheck s = false ->
  snd (ZH.inflate_p ans s zc fl) = snd (ZH.inflate_p None s zc fl).
Proof.
  intros ans s zc fl Hc. rewrite !(WT.inflate_p_shape _ s zc fl Hc).
  destruct (ZA.inf_loop ZS.ivar_ref fl (RA.W0 s zc)) as [stop w']. destruct stop as [|rc]; [| reflexivity].
  exact (leave_res_ask_irrel ans fl w').
Qed.

(** LRNGq's window clause, on the Z/ record *)
Lemma lrng_win : forall NI NO WN TOT0 w, SV0.LRNGq NI NO WN TOT0 (SV.wpad (trW w)) ->
  (WN = 0 <-> ZS.is_window_blk (ZS.w_s w) = None).
Proof.
  intros NI NO WN TOT0 w H. unfold SV0.LRNGq in H. cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & H6 & _). exact H6.
Qed.

Theorem z_held_noask : forall ans s zc fl, CPRE s zc -> ZS.is_window_blk s <> None ->
  snd (ZH.inflate_p ans s zc fl) = false.
Proof.
  intros ans s zc fl (HI & HZ & HU & HZC & HN4 & HWC) HWb.
  pose proof (RS2.INV_check s HI) as Hc.
  rewrite (WT.inflate_p_shape ans s zc fl Hc).
  pose proof HZ as (Hao & Hlen & _). pose proof (ZI.zlength_nonneg (ZI.zc_input zc)) as LN.
  destruct (Z.eq_dec (ZS.is_mode s) ZS.MEM) as [EM|NM].
  - assert (EW : ZS.is_mode (ZS.w_s (RA.W0 s zc)) = ZS.MEM).
    { unfold RA.W0, RA.s_entry. cbn [ZS.w_s]. rewrite EM. exact EM. }
    rewrite (ZES.inf_loop_MEM fl (RA.W0 s zc) EW) by (cbn [RA.W0 ZS.w_c ZS.icall_of_zcall ZS.ic_avail_in ZS.ic_avail_out]; lia).
    reflexivity.
  - set (NI := ZI.zlength (ZI.zc_input zc) + 4). set (NO := ZI.zc_avail_out zc).
    set (WN := ZI.arr_len (ZS.is_window s)). set (TOT0 := ZI.zs_total_out (ZI.zc_strm zc)).
    assert (NI32 : 0 <= NI < 2 ^ 32) by (unfold NI; lia).
    assert (NO32 : 0 <= NO < 2 ^ 32) by (unfold NO; lia).
    assert (HP : SV.pinvc NI NO WN TOT0 (SV.wpad (trW (RA.W0 s zc)))).
    { pose proof (SC.entryc (trIS s) (trZC zc) HU HZC HN4 HWC) as P. rewrite W1M_W0 in P. exact P. }
    assert (HJ : JB NI NO WN TOT0 (ZI.zc_avail_out zc) (ZI.zs_total_out (ZI.zc_strm zc)) (RA.W0 s zc)).
    { split; [| split].
      - exact (proj1 (ZES.WINV_entry' s zc HI HZ)).
      - exact HP.
      - unfold ZB.BK, ZB.caseA. cbn [RA.W0 ZS.w_s ZS.w_c ZS.w_r ZS.icall_of_zcall ZS.ic_outbuf ZS.ic_total_out ZS.ir_out].
        unfold ZI.arr_make. rewrite ZI.arr_len_init. split; [reflexivity|].
        assert (NS : ZS.is_mode s <> ZS.SYNC) by (intros ES; destruct HI as (_ & _ & HMf); rewrite ES in HMf; exact HMf).
        unfold RA.s_entry. destruct (Z.eqb_spec (ZS.is_mode s) ZS.TYPE) as [ET|ET]; cbn [ZS.is_mode ZS.iset_mode].
        + split; [unfold ZS.TYPEDO, ZS.MEM; lia|]. split; [unfold ZS.TYPEDO, ZS.SYNC; lia|]. left; split; reflexivity.
        + split; [exact NM|]. split; [exact NS|]. left; split; reflexivity. }
    assert (W0n : WN <> 0).
    { intros E0. apply HWb. pose proof (lrng_win NI NO WN TOT0 (RA.W0 s zc) (proj1 (proj2 HP))) as [X _].
      specialize (X E0). unfold RA.W0, RA.s_entry in X. cbn [ZS.w_s] in X.
      destruct (ZS.is_mode s =? ZS.TYPE); exact X. }
    pose proof (inf_loop_JL fl NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as PL.
    destruct (ZA.inf_loop ZS.ivar_ref fl (RA.W0 s zc)) as [stop [s1 c1 r1]].
    cbn [fst snd] in PL. destruct stop as [|rc]; [| reflexivity].
    destruct PL as (_ & _ & HL1 & _).
    assert (Wn1 : ZS.is_window_blk s1 <> None).
    { intros E1. apply W0n. exact (proj2 (lrng_win NI NO WN TOT0 (ZS.mkW s1 c1 r1) HL1) E1). }
    rewrite leave_res_ask_irrel. unfold WT.leave_res. cbv zeta. cbn [ZS.w_s ZS.w_c ZS.w_r].
    destruct (RA.lv_cond fl (RA.s_rest s1 r1) (RA.c_rest c1 r1) r1); [| reflexivity].
    destruct (RA.lv_pre_fields (RA.s_rest s1 r1) (RA.c_rest c1 r1) r1) as (F1 & F2 & F3 & _).
    unfold RR.uw_pure, WT.no_window. rewrite F3.
    change (ZS.is_window_blk (RA.s_rest s1 r1)) with (ZS.is_window_blk s1).
    destruct (ZS.is_window_blk s1); [reflexivity | exfalso; apply Wn1; reflexivity].
Qed.
