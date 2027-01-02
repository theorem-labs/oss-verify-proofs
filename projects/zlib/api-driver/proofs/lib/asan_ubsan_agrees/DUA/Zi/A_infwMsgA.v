(* g-residue (inflate() on ASan, the A_infwAll census,          ,           ): MSGV, the case tops' message
   hypothesis, proved at the driver's model (ivar_16). inflate_p's result message is NULL or one of inflate's literals
   10 .. 27 whenever the call's is:        's InflateResultOk.inf_loop_msg (the msg frame over the loop) and
   leave_tail_facts (the leave keeps the call record's msg). Neither needs a carrier or a length premise, so MSGV's
   UIc / WCL / zcall_ok premises go unused. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvW InflateInvC InflateInvCall
  InflateInvApi InflateInvRun InflateRc HarnessFacts InflateLeave.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCall InflateResultOk.
Import ListNotations.
Local Open Scope Z_scope.

(** the leave's result keeps the call record's msg *)
Lemma leave_msgA : forall ans flush s c r,
  zs_msg (zr_strm (snd (fst (inf_leave_p ans flush (mkW s c r))))) = ic_msg c.
Proof.
  intros ans flush s c r.
  assert (TAIL : forall s0, zs_msg (zr_strm (snd (leave_tail flush s0 (cRest c r) r))) = ic_msg c).
  { intros s0. destruct (InflateResultOk.leave_tail_facts flush s0 c r) as (_ & _ & _ & _ & _ & _ & T7). exact T7. }
  unfold inf_leave_p. rewrite RESTORE_eq. cbv zeta. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |];
    cbn [fst snd].
  all: first [apply TAIL | unfold zret_of_icall, zstrm_of_icall, cRest; reflexivity].
Qed.

(** MSGV, as A_infwAll states it *)
Theorem msgv_okA : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
  InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
  (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
  zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
  \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
Proof.
  intros ans s zc fl _ _ _ HM.
  assert (K : zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = zs_msg (zc_strm zc)
              \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27).
  { destruct (inflateStateCheck s) eqn:Hc.
    - left. unfold HarnessFacts.inflate_p. rewrite Hc. reflexivity.
    - rewrite (InflateCall.inflate_p_W1M ivar_16 ans s zc fl Hc).
      assert (M0 : InflateResultOk.mok (zs_msg (zc_strm zc)) (w_c (W1M s (icall_of_zcall zc))))
        by (left; reflexivity).
      pose proof (InflateResultOk.inf_loop_msg (zs_msg (zc_strm zc)) ivar_16 fl _ M0) as MS.
      unfold InflateResultOk.mok in MS.
      destruct (inf_loop ivar_16 fl (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [snd w_c] in MS.
      destruct stop as [|rc]; cbv beta iota.
      + rewrite leave_msgA. exact MS.
      + exact MS. }
  destruct K as [K|K]; [rewrite K; exact HM | right; exact K].
Qed.
