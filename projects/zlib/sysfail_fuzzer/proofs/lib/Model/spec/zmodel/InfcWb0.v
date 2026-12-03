(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb ModelRel
  InflateInv InflateInvApi InflateInvCall HarnessFacts InflateLeave InflateCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvC InflateInvW InflatePad InfcLoop InfcCall.
Local Open Scope Z_scope.

 
Lemma SRNGq_wbits : forall s, SRNGq s -> is_wbits s = 0 \/ 8 <= is_wbits s <= 23.
Proof. intros s H. do 8 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

 
Theorem win0 : forall s, WCL s -> is_wrap s <> 0 -> is_wbits s = 0 -> is_window_blk s = None.
Proof. intros s W _ Hb. exact (proj2 (proj2 (W Hb))). Qed.

 

 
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
   
  rewrite (InflatePad.inf_loop_pad iv flush (W1M s (icall_of_zcall zc)) ltac:(rewrite EQ; cbn [fst]; discriminate)), EQ
    in X, XW.
  cbv zeta in X, XW. cbn [fst snd] in X, XW.
  rewrite wpad_eq in X, XW. cbn [w_s w_c w_r] in X, XW.
  destruct X as (LR & _). apply LRNGq_S in LR. destruct (SRNGq_wbits _ LR) as [B0|B8]; [| lia].
  exfalso. destruct XW as [WC D]. cbn [w_s w_r] in WC, D.
  destruct (WC B0) as (_ & [M|M] & _); [| lia].
  unfold padr in D. destruct r'. cbn in D, Ho. apply Ho, D. rewrite M. unfold HEAD, DICT. lia.
Qed.
