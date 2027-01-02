(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*                    (HNE-2, both builds; image-free; pc-inflate        item 1,           's smodS       ): one
   inflate call at ivar_ref keeps gzio's zri model part, smodS = UI /\ WCL /\ is_bits <= 39 /\ LXSw
   (GzI/IRepS 8909bdba; stated here by its conjuncts, so this file loads no gzio file).
   - UI: InflateCall.inflate_p_post; WCL: InflateCall.inflate_p_wcl; bits <= 39: InfcCall.postc (UIc);
   - LXSw = LXN /\ BKm (InflateCarInflate.lxsw_split): LXN by [inflate_p_lxn_ref] (InflateCarInflate.inflate_p_lxn
     word for word over InflateLxsFrameR.inf_loop_lxn_ref, at iv_16 = false), BKm by InflateBkOk.inflate_p_bk_uic
     (iv_aux only). NEW. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvC Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateLeave
  Core.ZlibSpec.zmodel.InflateCarDef Core.ZlibSpec.zmodel.InflateCarrier Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflatePHead
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateHead Core.ZlibSpec.zmodel.InflateHmBridge
  Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InfcWb0 Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InflatePad ubsan_halts.ZlibSpec.zmodel.FillWinModel Core.ZlibSpec.zmodel.InflateCall
  Core.ZlibSpec.zmodel.InflateLxsFrame Core.ZlibSpec.zmodel.InflateBkOk Core.ZlibSpec.zmodel.InflateCarInflate
  Core.ZlibSpec.zmodel.InflateLxsFrameR.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

Lemma inflate_p_lxn_ref : forall iv ans s zc flush, iv_16 iv = false -> UIc s -> WCL s -> zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateLxsFrame.LXN s -> InflateLxsFrame.LXN (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush H16 U W ZC N4 L.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact L.
  - rewrite (InflateCall.inflate_p_W1M iv ans s zc flush Hc).
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (InfcCall.entryc s zc U ZC N4 W) as PI.
    pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
    pose proof (InfcLoop.inf_loop_exit_wcl iv flush _ _ _ _ HNI4 HNO _ PI) as XW.
    assert (L0 : InflateLxsFrame.LXN (w_s (W1M s (icall_of_zcall zc)))).
    { unfold W1M, s_entryM. cbn [w_s]. exact (InflateLxsFrame.lxn_sent s L). }
    pose proof (InflateLxsFrameR.inf_loop_lxn_ref iv flush _ H16 L0) as XL.
    (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in); the leave reads it exactly *)
    destruct (InflatePad.inf_loop_pad_ex iv flush (W1M s (icall_of_zcall zc))) as (tq & EQ0 & Etq).
    rewrite EQ0 in X, XW. cbv zeta in X, XW. cbn [fst snd] in X, XW.
    destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, XW, XL, Etq |- *.
    rewrite InflatePad.tin_set_eq in X, XW. cbn [w_c] in Etq.
    destruct stop as [|rc].
    + rewrite (Etq ltac:(discriminate)), InflatePad.icset_total_in_id in X, XW.
      rewrite InflatePad.wpad_eq in X, XW. cbn [w_s w_c w_r] in X, XW, XL.
      destruct X as (LR & _).
      rewrite <- (InfcCall.leave_state_pad ans flush (mkW s' c' r')). rewrite InflatePad.wpad_eq. cbn [w_s w_c w_r].
      apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. destruct WI as (WL & _ & WNiff & Wsz).
      apply InflateCarInflate.leave_lxn; [rewrite WL; exact Wsz | rewrite WL; exact WNiff | exact XW| exact XL].
    + cbn [fst w_s]. exact XL.
Qed.

(** gzio's zri model part through one inflate call at ivar_ref *)
Theorem smod_inflate_ref : forall ans s zc flush,
  UI s -> WCL s -> is_bits s <= 39 -> LXSw s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let s' := fst (fst (inflate_p ivar_ref ans s zc flush)) in
  UI s' /\ WCL s' /\ is_bits s' <= 39 /\ LXSw s'.
Proof.
  intros ans s zc flush U W B X ZC N4. cbv zeta.
  assert (UC : UIc s) by (destruct U as (U1 & U2 & _ & U4); exact (conj U1 (conj U2 (conj B U4)))).
  pose proof (InflateCall.inflate_p_post ivar_ref ans s zc flush U ZC W) as PP.
  pose proof (InflateCall.inflate_p_wcl ivar_ref ans s zc flush U ZC W) as PW.
  pose proof (InfcCall.postc ivar_ref ans s zc flush UC ZC N4 W) as PU.
  pose proof (proj1 (InflateCarInflate.lxsw_split s) X) as [XN XB].
  pose proof (inflate_p_lxn_ref ivar_ref ans s zc flush eq_refl UC W ZC N4 XN) as PX.
  pose proof (InflateBkOk.inflate_p_bk_uic ivar_ref ans s zc flush eq_refl UC W ZC N4 XB) as PK.
  destruct (inflate_p ivar_ref ans s zc flush) as [[s' z] a]. cbn [fst] in PP, PW, PU, PX, PK |- *.
  destruct PP as [U' _]. destruct PU as (_ & _ & B' & _).
  refine (conj U' (conj PW (conj B' _))).
  apply (proj2 (InflateCarInflate.lxsw_split s')). split; [exact PX| exact PK].
Qed.
