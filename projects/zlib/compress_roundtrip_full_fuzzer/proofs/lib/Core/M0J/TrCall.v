(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (c): one inflate call. W5's pure call (Z/ HarnessSmall.inflate_p,
   through W5P Z_infl_top_pure.inflate_p_shape) against spec/zmodel's (HarnessFacts.inflate_p at ivar_ref), from a
   state both models' entry invariants accept (CPRE: W5's INV / ZC, spec/zmodel's UIc / zcall_ok / WCL, the input
   below 2^32 - 4). The window ask always agrees; the answer agrees whenever the window is granted or not asked for;
   on a denied window W5's answer is IRealS.inflate_den's (tr_inflate_den). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrLoop
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrDisp Core.M0J.TrCheck Core.M0J.TrLoopI Core.M0J.TrLoopJ
  Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi
  Core.ZlibSpec.zmodel.InfcCall.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(** a stream in MEM returns at once, in both models *)
Lemma disp_MEM : forall iv flush w, ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) =
  ubsan_halts.Z.InflateState.MEM -> ubsan_halts.Z.InflateArms.dispatch iv flush w = ubsan_halts.Z.InflateState.ARet
  ubsan_halts.Z.ZIface.Z_MEM_ERROR w.
Proof.
  intros iv flush [s c r] E. cbn [ubsan_halts.Z.InflateState.w_s] in E. unfold ubsan_halts.Z.InflateArms.dispatch,
    ubsan_halts.Z.InflateState.abind, ubsan_halts.Z.InflateState.gs. cbv beta iota zeta. cbn
    [ubsan_halts.Z.InflateState.w_s].
  rewrite E. reflexivity.
Qed.

Lemma tr_inf_loop_MEM : forall flush w, ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) =
  ubsan_halts.Z.InflateState.MEM ->
  trLR (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref flush w) =
    ubsan_halts.ZlibSpec.zmodel.InflateArms.inf_loop ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush (trW w).
Proof.
  intros flush w E. unfold ubsan_halts.Z.InflateArms.inf_loop, ubsan_halts.ZlibSpec.zmodel.InflateArms.inf_loop. cbv
    beta.
  assert (EF : ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c (trW
    w)) = ubsan_halts.Z.InflateState.ic_avail_in (ubsan_halts.Z.InflateState.w_c w)
               /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
                 (trW w)) = ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.InflateState.w_c w)) by (split;
                 reflexivity).
  destruct EF as [E1 E2]. rewrite E1, E2.
  apply (tr_iterZ_inv (fun a => ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s a) =
    ubsan_halts.Z.InflateState.MEM) trW trLR); [| | | exact E].
  - intros a Ha. cbv beta.
    assert (NC : ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s a) <>
      ubsan_halts.Z.InflateState.CHECK) by (rewrite Ha; unfold ubsan_halts.Z.InflateState.MEM,
      ubsan_halts.Z.InflateState.CHECK; lia).
    rewrite <- tr_ivar_ref, <- (tr_dispatch_nc ubsan_halts.Z.InflateState.ivar_ref flush a NC).
    destruct (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush a); reflexivity.
  - intros a a1 Ha Es. cbv beta in Es. rewrite (disp_MEM ubsan_halts.Z.InflateState.ivar_ref flush a Ha) in Es.
    discriminate Es.
  - intros a _. reflexivity.
Qed.

(** spec/zmodel's call, in W5's shape *)
Lemma s_inflate_p_shape : forall ans s zc flush, ubsan_halts.Z.Inflate.inflateStateCheck s = false ->
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans (trIS s)
    (trZC zc) flush
  = (let '(stop, w) := ubsan_halts.ZlibSpec.zmodel.InflateArms.inf_loop
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush (trW (ubsan_halts.Z.RefInflate_runA.W0 s zc)) in
     match stop with
     | ubsan_halts.ZlibSpec.zmodel.InflateArms.SRet rc => ((ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w,
       ubsan_halts.ZlibSpec.zmodel.InflateState.zret_of_icall (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) rc),
       None)
     | ubsan_halts.ZlibSpec.zmodel.InflateArms.SLeave => ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inf_leave_p ans flush
       w
     end).
Proof.
  intros ans s zc flush Hc. unfold ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZlibSpec.zmodel.Inflate.inflateStateCheck
    (trIS s)) with (ubsan_halts.Z.Inflate.inflateStateCheck s). rewrite Hc.
  unfold ubsan_halts.Z.RefInflate_runA.W0, ubsan_halts.Z.RefInflate_runA.s_entry. change
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (trIS s) =? ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE) with
    (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE).
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE); reflexivity.
Qed.

(** the leave's needs from the loop's exit invariant *)
Lemma LVOK_of_JL : forall NI NO WN TOT0 s c r, 0 <= NO < 2 ^ 32 -> JL NI NO WN TOT0 (ubsan_halts.Z.InflateState.mkW s c
  r) -> LVOK s c r.
Proof.
  intros NI NO WN TOT0 s c r NO32 (HW & HM & HL & HX).
  destruct (lrng_facts NI NO WN TOT0 s c r HL) as (P0 & L0 & PL & LO & OP & OB).
  unfold ubsan_halts.Z.RefInflateSafeD.WINV in HW. cbn [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c
    ubsan_halts.Z.InflateState.w_r] in HW. cbv zeta in HW. destruct HW as (_ & _ & HMF & _).
  cbn [ubsan_halts.Z.InflateState.w_s] in HM. split; [lia|]. intros HWr HO.
  destruct (Z_le_gt_dec (ubsan_halts.Z.InflateState.is_mode s) ubsan_halts.Z.InflateState.DICT) as [LD|GD].
  - exfalso. apply HO. destruct HX as [_ HX]. assert (X : ubsan_halts.Z.InflateState.ir_out r =
    ubsan_halts.Z.InflateState.ir_left r) by exact (HX LD). lia.
  - destruct (chk_of NI NO WN TOT0 NO32 s c r HMF HL ltac:(lia) HM) as [F|[Ca Fa]]; [left; exact F | right; split; [exact Ca|]].
    unfold chk_slice in Fa. cbn [ubsan_halts.Z.InflateState.w_r ubsan_halts.Z.InflateState.w_c] in Fa. cbv zeta in Fa.
    rewrite (wrap32_small (ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r) ltac:(lia)) in
      Fa. exact Fa.
Qed.

(** the entry facts both models need *)
Definition CPRE (s : ubsan_halts.Z.InflateState.inflate_state) (zc : ubsan_halts.Z.ZIface.ZCall) : Prop :=
  ubsan_halts.Z.RefInflateSafeD.INV s /\ ubsan_halts.Z.RefInflateEqS.ZC zc /\ Core.ZlibSpec.zmodel.InflateInvC.UIc (trIS
    s) /\ Core.ZlibSpec.zmodel.InflateInvCall.zcall_ok (trZC zc) /\ ubsan_halts.Z.ZIface.zlength
    (ubsan_halts.Z.ZIface.zc_input zc) + 4 < 2 ^ 32
  /\ ubsan_halts.ZlibSpec.zmodel.InflateInvW.WCL (trIS s).

Lemma W1M_W0 : forall s zc,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZlibSpec.zmodel.InflateInvApi.W1M (trIS s)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.icall_of_zcall (trZC zc)) = trW (ubsan_halts.Z.RefInflate_runA.W0 s zc).
Proof.
  intros s zc. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZlibSpec.zmodel.InflateInvApi.W1M,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZlibSpec.zmodel.InflateInvApi.s_entryM,
    ubsan_halts.Z.RefInflate_runA.W0, ubsan_halts.Z.RefInflate_runA.s_entry.
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (trIS s) =? ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE)
    with (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE).
  destruct (ubsan_halts.Z.InflateState.is_mode s =? ubsan_halts.Z.InflateState.TYPE); reflexivity.
Qed.

Theorem tr_inflate_p : forall ans s zc flush, CPRE s zc ->
  (snd (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc flush) = true <-> snd
    (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans (trIS s)
    (trZC zc) flush) <> None)
  /\ ((ans <> None \/ snd (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc flush) = false) ->
      fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans
        (trIS s) (trZC zc) flush)
      = (trIS (fst (fst (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc flush))), trZR (snd (fst
        (ubsan_halts.Z.HarnessSmall.inflate_p ans s zc flush))))).
Proof.
  intros ans s zc flush (HI & HZ & HU & HZC & HN4 & HWC).
  pose proof (ubsan_halts.Z.RefInflateSafeS2.INV_check s HI) as Hc.
  rewrite (ubsan_halts.W5P.P.Z_infl_top_pure.inflate_p_shape ans s zc flush Hc), (s_inflate_p_shape ans s zc flush Hc).
  pose proof HZ as (Hao & Hlen & _). pose proof (ubsan_halts.Z.ZIface.zlength_nonneg (ubsan_halts.Z.ZIface.zc_input zc))
    as LN.
  destruct (Z.eq_dec (ubsan_halts.Z.InflateState.is_mode s) ubsan_halts.Z.InflateState.MEM) as [EM|NM].
  - assert (EW : ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s (ubsan_halts.Z.RefInflate_runA.W0 s
    zc)) = ubsan_halts.Z.InflateState.MEM).
    { unfold ubsan_halts.Z.RefInflate_runA.W0, ubsan_halts.Z.RefInflate_runA.s_entry. cbn
      [ubsan_halts.Z.InflateState.w_s]. rewrite EM. exact EM. }
    rewrite <- (tr_inf_loop_MEM flush _ EW).
    rewrite (ubsan_halts.Z.RefInflateEqS.inf_loop_MEM flush (ubsan_halts.Z.RefInflate_runA.W0 s zc) EW) by (cbn
      [ubsan_halts.Z.RefInflate_runA.W0 ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.icall_of_zcall
      ubsan_halts.Z.InflateState.ic_avail_in ubsan_halts.Z.InflateState.ic_avail_out]; lia).
    cbn [trLR trStop fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
    intros _. reflexivity.
  - set (NI := ubsan_halts.Z.ZIface.zlength (ubsan_halts.Z.ZIface.zc_input zc) + 4). set (NO :=
    ubsan_halts.Z.ZIface.zc_avail_out zc).
    set (WN := ubsan_halts.Z.ZIface.arr_len (ubsan_halts.Z.InflateState.is_window s)). set (TOT0 :=
      ubsan_halts.Z.ZIface.zs_total_out (ubsan_halts.Z.ZIface.zc_strm zc)).
    assert (NI32 : 0 <= NI < 2 ^ 32) by (unfold NI; pose proof (ubsan_halts.Z.ZIface.zlength_nonneg
      (ubsan_halts.Z.ZIface.zc_input zc)); lia).
    assert (NO32 : 0 <= NO < 2 ^ 32) by (unfold NO; lia).
    assert (HJ : JB NI NO WN TOT0 (ubsan_halts.Z.ZIface.zc_avail_out zc) (ubsan_halts.Z.ZIface.zs_total_out
      (ubsan_halts.Z.ZIface.zc_strm zc)) (ubsan_halts.Z.RefInflate_runA.W0 s zc)).
    { split; [| split].
      - exact (proj1 (ubsan_halts.Z.RefInflateEqS.WINV_entry' s zc HI HZ)).
      - pose proof (InfcCall.entryc (trIS s) (trZC zc) HU HZC HN4 HWC) as P. rewrite W1M_W0 in P. exact P.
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
    pose proof (tr_inf_loop_J flush NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as EL.
    pose proof (inf_loop_JL flush NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as PL.
    rewrite <- EL. destruct (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref flush
      (ubsan_halts.Z.RefInflate_runA.W0 s zc)) as [stop [s1 c1 r1]].
    cbn [trLR trStop fst snd] in *. destruct stop as [|rc].
    + exact (tr_leave ans flush s1 c1 r1 (LVOK_of_JL NI NO WN TOT0 s1 c1 r1 NO32 PL)).
    + split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |]. intros _. reflexivity.
Qed.
