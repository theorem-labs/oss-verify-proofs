(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9z-model,           ; (B') with WCL's r6 form,           ): WIN0, ASKWB and postw (inflate keeps WCL), the
   window-bits facts       's J6U call layer cites (J6U/InflWb0), over the relaxed SRNGq (wbits 0 or 8..15) and pinvc's
   appended WCL. postw: the loop leaves with WCLX (InfcLoop.inf_loop_exit_wcl), and the leave keeps WCL: at wbits 0 the
   loop is in HEAD (no output yet) or past BAD with no window (so wsize 0), so the leave neither updates nor allocates a
   window, and its tail keeps mode, wrap, wbits and the window. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflateLeave Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateInvC
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflatePad Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InfcCall.
Local Open Scope Z_scope.

(** SRNGq's ninth conjunct: wbits is 0 (no header yet) or 8..23 (16..23 only in today's model, after a bad header) *)
Lemma SRNGq_wbits : forall s, SRNGq s -> is_wbits s = 0 \/ 8 <= is_wbits s <= 23.
Proof. intros s H. do 8 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

(** WIN0: no window while wbits is 0 (wrap <> 0) *)
Theorem win0 : forall s, WCL s -> is_wrap s <> 0 -> is_wbits s = 0 -> is_window_blk s = None.
Proof. intros s W _ Hb. exact (proj2 (proj2 (W Hb))). Qed.

(* the leave lemmas (leave_keeps, leave_wcl, ...) are InflateCall's *)

(** postw: inflate_p keeps WCL *)
Theorem postw : forall (iv : ivariant) ans s zc flush,
  UIc s -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> WCL (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush U W ZC N4.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact W.
  - rewrite (inflate_p_W1M iv ans s zc flush Hc).
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (entryc s zc U ZC N4 W) as PI.
    pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
    pose proof (InfcLoop.inf_loop_exit_wcl iv flush _ _ _ _ HNI4 HNO _ PI) as XW.
    (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in); the leave reads it exactly,
       a return reads the state part only *)
    destruct (InflatePad.inf_loop_pad_ex iv flush (W1M s (icall_of_zcall zc))) as (tq & EQ0 & Etq).
    rewrite EQ0 in X, XW. cbv zeta in X, XW. cbn [fst snd] in X, XW.
    destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, XW, Etq |- *.
    rewrite InflatePad.tin_set_eq in X, XW. cbn [w_c] in Etq.
    destruct stop as [|rc]; [rewrite (Etq ltac:(discriminate)), InflatePad.icset_total_in_id in X, XW|].
    all: rewrite wpad_eq in X, XW; cbn [w_s w_c w_r] in X, XW.
    all: destruct X as (LR & _).
    + rewrite <- (leave_state_pad ans flush (mkW s' c' r')). rewrite wpad_eq. cbn [w_s w_c w_r].
      apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. destruct WI as (WL & _ & WNiff & Wsz).
      apply leave_wcl; [rewrite WL; exact Wsz | rewrite WL; exact WNiff | exact XW].
    + cbn [fst w_s]. exact (proj1 XW).
Qed.

(** ASKWB: a call that produced output and leaves before BAD leaves with wbits >= 8 (at wbits 0 the loop would be in
    HEAD, which has produced no output). The wrap premise is unused since WCL's r6 form; it stays as cited *)
Theorem askwb : forall (iv : ivariant) (flush : Z) s zc s' c' r',
  UIc s -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> is_wrap s <> 0 -> is_mode s' < BAD ->
  inf_loop iv flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r') ->
  ir_out r' <> ir_left r' -> 8 <= is_wbits s'.
Proof.
  intros iv flush s zc s' c' r' U W ZC N4 _ Hm EQ Ho.
  pose proof (zcall_NO zc ZC) as HNO. pose proof (zcall_NI zc ZC) as HNI.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (entryc s zc U ZC N4 W) as PI.
  pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (InfcLoop.inf_loop_exit_wcl iv flush _ _ _ _ HNI4 HNO _ PI) as XW.
  (* [14]                            a leave is not the need-dictionary return, so InflatePad.inf_loop_pad applies *)
  rewrite (InflatePad.inf_loop_pad iv flush (W1M s (icall_of_zcall zc)) ltac:(rewrite EQ; cbn [fst]; discriminate)), EQ
    in X, XW.
  cbv zeta in X, XW. cbn [fst snd] in X, XW.
  rewrite wpad_eq in X, XW. cbn [w_s w_c w_r] in X, XW.
  destruct X as (LR & _). apply LRNGq_S in LR. destruct (SRNGq_wbits _ LR) as [B0|B8]; [| lia].
  exfalso. destruct XW as [WC D]. cbn [w_s w_r] in WC, D.
  destruct (WC B0) as (_ & [M|M] & _); [| lia].
  unfold padr in D. destruct r'. cbn in D, Ho. apply Ho, D. rewrite M. unfold HEAD, DICT. lia.
Qed.
