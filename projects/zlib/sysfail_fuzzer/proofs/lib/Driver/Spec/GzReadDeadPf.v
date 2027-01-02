(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateArms InflateHead
  GzHeader InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS GzReadDeadS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma loop_first_leave : forall iv fl x x',
  0 < 64 * (InflateState.ic_avail_in (InflateState.w_c (fst x)) + InflateState.ic_avail_out (InflateState.w_c (fst x)) + 64) ->
  InflateHead.dispatch_h iv fl x = InflateHead.HLeave x' -> InflateHead.inf_loop_h iv fl x = (InflateArms.SLeave, x').
Proof. intros iv fl x x' F E. unfold InflateHead.inf_loop_h. rewrite ZIface.iterZ_step by exact F. rewrite E. reflexivity. Qed.

Lemma loop_first_ret : forall iv fl x rc x',
  0 < 64 * (InflateState.ic_avail_in (InflateState.w_c (fst x)) + InflateState.ic_avail_out (InflateState.w_c (fst x)) + 64) ->
  InflateHead.dispatch_h iv fl x = InflateHead.HRet rc x' -> InflateHead.inf_loop_h iv fl x = (InflateArms.SRet rc, x').
Proof. intros iv fl x rc x' F E. unfold InflateHead.inf_loop_h. rewrite ZIface.iterZ_step by exact F. rewrite E. reflexivity. Qed.

 
Lemma dh_low : forall iv fl w hd,
  InflateState.is_mode (InflateState.w_s w) = InflateState.BAD \/ InflateState.is_mode (InflateState.w_s w) = InflateState.MEM
  \/ InflateState.is_mode (InflateState.w_s w) = InflateState.SYNC \/ InflateState.is_mode (InflateState.w_s w) = InflateState.DICT ->
  InflateHead.dispatch_h iv fl (w, hd) = InflateHead.hlift (InflateArms.dispatch iv fl) (w, hd).
Proof.
  intros iv fl w hd E. unfold InflateHead.dispatch_h, InflateHead.hbind, InflateHead.hgs. cbn [fst].
  destruct E as [E|[E|[E|E]]]; rewrite E; reflexivity.
Qed.

Lemma d_BAD : forall iv fl w, InflateState.is_mode (InflateState.w_s w) = InflateState.BAD ->
  InflateArms.dispatch iv fl w = InflateArms.arm_BAD w.
Proof. intros iv fl w E. unfold InflateArms.dispatch, InflateState.abind, InflateState.gs. rewrite E. reflexivity. Qed.
Lemma d_MEM : forall iv fl w, InflateState.is_mode (InflateState.w_s w) = InflateState.MEM ->
  InflateArms.dispatch iv fl w = InflateArms.arm_MEM w.
Proof. intros iv fl w E. unfold InflateArms.dispatch, InflateState.abind, InflateState.gs. rewrite E. reflexivity. Qed.
Lemma d_SYNC : forall iv fl w, InflateState.is_mode (InflateState.w_s w) = InflateState.SYNC ->
  InflateArms.dispatch iv fl w = InflateArms.arm_SYNC w.
Proof. intros iv fl w E. unfold InflateArms.dispatch, InflateState.abind, InflateState.gs. rewrite E. reflexivity. Qed.
Lemma d_DICT : forall iv fl w, InflateState.is_mode (InflateState.w_s w) = InflateState.DICT ->
  InflateArms.dispatch iv fl w = InflateArms.arm_DICT iv fl w.
Proof. intros iv fl w E. unfold InflateArms.dispatch, InflateState.abind, InflateState.gs. rewrite E. reflexivity. Qed.

Lemma arm_DICT_nd : forall iv fl w, InflateState.is_havedict (InflateState.w_s w) = 0 ->
  exists w', InflateArms.arm_DICT iv fl w = InflateState.ARet ZIface.Z_NEED_DICT w'
    /\ InflateState.is_mode (InflateState.w_s w') = InflateState.is_mode (InflateState.w_s w)
    /\ InflateState.is_havedict (InflateState.w_s w') = 0
    /\ InflateState.ic_next_out (InflateState.w_c w') = InflateState.ir_put (InflateState.w_r w).
Proof.
  intros iv fl w E. unfold InflateArms.arm_DICT, InflateState.abind, InflateState.gs. cbv beta iota. rewrite E.
  cbv beta iota delta [Z.eqb InflateState.amodify InflateState.gr InflateState.uc InflateState.areturn].
  eexists; split; [reflexivity|]. cbn. auto.
Qed.

Lemma dh_BAD : forall iv fl w hd, InflateState.is_mode (InflateState.w_s w) = InflateState.BAD ->
  InflateHead.dispatch_h iv fl (w, hd)
  = InflateHead.HLeave (InflateState.wset_r w (InflateState.irset_ret (InflateState.w_r w) ZIface.Z_DATA_ERROR), hd).
Proof.
  intros iv fl w hd E. rewrite dh_low by (left; exact E). unfold InflateHead.hlift. cbv beta iota.
  rewrite d_BAD by exact E. reflexivity.
Qed.
Lemma dh_MEM : forall iv fl w hd, InflateState.is_mode (InflateState.w_s w) = InflateState.MEM ->
  InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet ZIface.Z_MEM_ERROR (w, hd).
Proof.
  intros iv fl w hd E. rewrite dh_low by (right; left; exact E). unfold InflateHead.hlift. cbv beta iota.
  rewrite d_MEM by exact E. reflexivity.
Qed.
Lemma dh_SYNC : forall iv fl w hd, InflateState.is_mode (InflateState.w_s w) = InflateState.SYNC ->
  InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet ZIface.Z_STREAM_ERROR (w, hd).
Proof.
  intros iv fl w hd E. rewrite dh_low by (right; right; left; exact E). unfold InflateHead.hlift. cbv beta iota.
  rewrite d_SYNC by exact E. reflexivity.
Qed.
Lemma dh_DICT : forall iv fl w hd, InflateState.is_mode (InflateState.w_s w) = InflateState.DICT ->
  InflateState.is_havedict (InflateState.w_s w) = 0 ->
  exists w', InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet ZIface.Z_NEED_DICT (w', hd)
    /\ InflateState.is_mode (InflateState.w_s w') = InflateState.DICT
    /\ InflateState.is_havedict (InflateState.w_s w') = 0
    /\ InflateState.ic_next_out (InflateState.w_c w') = InflateState.ir_put (InflateState.w_r w).
Proof.
  intros iv fl w hd E H. rewrite dh_low by (right; right; right; exact E). unfold InflateHead.hlift. cbv beta iota.
  rewrite d_DICT by exact E. destruct (arm_DICT_nd iv fl w H) as (w' & A & M & D & N). rewrite A.
  exists w'. rewrite M, E. auto.
Qed.

 
Lemma went_fields : forall st zc, (InflateState.is_mode st =? InflateState.TYPE) = false ->
  InflateState.w_s (InflateHmBridge.went st zc) = st
  /\ InflateState.w_c (InflateHmBridge.went st zc) = InflateState.icall_of_zcall zc
  /\ InflateState.ir_put (InflateState.w_r (InflateHmBridge.went st zc)) = 0.
Proof. intros st zc T. unfold InflateHmBridge.went. rewrite T. cbn. auto. Qed.

Lemma went_fuel : forall st zc, (InflateState.is_mode st =? InflateState.TYPE) = false -> 0 <= ZIface.zc_avail_out zc ->
  0 < 64 * (InflateState.ic_avail_in (InflateState.w_c (InflateHmBridge.went st zc))
            + InflateState.ic_avail_out (InflateState.w_c (InflateHmBridge.went st zc)) + 64).
Proof.
  intros st zc T R. destruct (went_fields st zc T) as (_ & C & _). rewrite C. cbn. unfold ZIface.zlength. lia.
Qed.

Lemma lv_pre_next_out : forall w,
  InflateState.ic_next_out (snd (InflateHmBridge.lv_pre w)) = InflateState.ir_put (InflateState.w_r w).
Proof.
  intros w. unfold InflateHmBridge.lv_pre, InflateState.RESTORE. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

 
Lemma deadst_cases : forall st, GzReadCarS.deadst st = true -> Inflate.inflateStateCheck st = false ->
  InflateState.is_mode st = InflateState.BAD \/ InflateState.is_mode st = InflateState.MEM
  \/ InflateState.is_mode st = InflateState.SYNC
  \/ (InflateState.is_mode st = InflateState.DICT /\ InflateState.is_havedict st = 0).
Proof.
  intros st D C. unfold GzReadCarS.deadst in D. rewrite C, Bool.orb_false_r in D.
  repeat rewrite Bool.orb_true_iff in D. rewrite Bool.andb_true_iff in D. rewrite !Z.eqb_eq in D. tauto.
Qed.

Lemma deadst_of : forall st,
  InflateState.is_mode st = InflateState.BAD \/ InflateState.is_mode st = InflateState.MEM
  \/ InflateState.is_mode st = InflateState.SYNC
  \/ (InflateState.is_mode st = InflateState.DICT /\ InflateState.is_havedict st = 0) ->
  GzReadCarS.deadst st = true.
Proof.
  intros st [E|[E|[E|[E H]]]]; unfold GzReadCarS.deadst; rewrite E; try rewrite H; reflexivity.
Qed.


 
Definition deadR_concl (st' : InflateState.inflate_state) (zr : ZIface.ZRet) : Prop :=
  ZIface.zr_output zr = [] /\ GzReadCarS.deadst st' = true
  /\ In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT].

Lemma deadR_check : forall St (hooks : ZIface.zhooks St) st zc fl hd g st' zr hd' g',
  Inflate.inflateStateCheck st = true ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' C H.
  unfold InflateHead.inflate_hm in H. rewrite C in H. unfold ZIface.sret in H.
  injection H as E1 E2 E3 E4. subst st' zr. split; [reflexivity|]. split.
  - unfold GzReadCarS.deadst. rewrite C, Bool.orb_true_r. reflexivity.
  - cbn. right; right; left; reflexivity.
Qed.

Lemma mode_check : forall st m, InflateState.is_mode st = m -> InflateState.HEAD <= m <= InflateState.SYNC ->
  Inflate.inflateStateCheck st = false.
Proof.
  intros st m E B. unfold Inflate.inflateStateCheck. rewrite E.
  destruct (Z.ltb_spec m InflateState.HEAD); [lia|]. destruct (Z.ltb_spec InflateState.SYNC m); [lia|]. reflexivity.
Qed.

Lemma out_nil : forall c, InflateState.ic_next_out c = 0 -> ZIface.zr_output (InflateState.zret_of_icall c 0) = [].
Proof. intros c N. unfold InflateState.zret_of_icall. cbn [ZIface.zr_output]. rewrite N. reflexivity. Qed.
Lemma out_nil_rc : forall c rc, ZIface.zr_output (InflateState.zret_of_icall c rc) = ZIface.zr_output (InflateState.zret_of_icall c 0).
Proof. reflexivity. Qed.
Lemma rc_of : forall c rc, ZIface.zr_rc (InflateState.zret_of_icall c rc) = rc.
Proof. reflexivity. Qed.

Lemma leave_some : forall fl w a s', InflateHmBridge.lv_so fl w a = Some s' ->
  InflateState.is_mode (InflateState.w_s w) = InflateState.BAD -> InflateState.ir_put (InflateState.w_r w) = 0 ->
  InflateState.ir_ret (InflateState.w_r w) = ZIface.Z_DATA_ERROR ->
  deadR_concl s' (InflateState.zret_of_icall (snd (InflateHmBridge.lv_pre w)) (InflateHmBridge.lv_ret fl w)).
Proof.
  intros fl w a s' ES E P RT. split; [|split].
  - rewrite out_nil_rc. apply out_nil. rewrite lv_pre_next_out. exact P.
  - apply deadst_of. left. rewrite (InflateHmBridge.lv_so_mode fl w a s' ES). exact E.
  - rewrite rc_of. unfold InflateHmBridge.lv_ret. rewrite RT.
    change (ZIface.Z_DATA_ERROR =? ZIface.Z_OK) with false. rewrite Bool.andb_false_r. left. reflexivity.
Qed.

Lemma leave_none : forall w, InflateState.ir_put (InflateState.w_r w) = 0 ->
  deadR_concl (InflateState.iset_mode (fst (InflateHmBridge.lv_pre w)) InflateState.MEM)
    (InflateState.zret_of_icall (snd (InflateHmBridge.lv_pre w)) ZIface.Z_MEM_ERROR).
Proof.
  intros w P. split; [|split].
  - rewrite out_nil_rc. apply out_nil. rewrite lv_pre_next_out. exact P.
  - apply deadst_of. right; left. reflexivity.
  - rewrite rc_of. right; left. reflexivity.
Qed.

Lemma leave_concl : forall St (hooks : ZIface.zhooks St) (fl : Z) (w : InflateState.iw) (g : St)
    (x : InflateState.inflate_state * ZIface.ZRet) (g1 : St),
  InflateHead.inf_leave_h hooks fl w g = Prog.MRet (x, g1) ->
  InflateState.is_mode (InflateState.w_s w) = InflateState.BAD -> InflateState.ir_put (InflateState.w_r w) = 0 ->
  InflateState.ir_ret (InflateState.w_r w) = ZIface.Z_DATA_ERROR ->
  deadR_concl (fst x) (snd x).
Proof.
  intros St hooks fl w g x g1 EL E P RT.
  destruct (InflateHmBridge.inf_leave_h_ret hooks fl w g x g1 EL) as [a EX]. subst x.
  unfold InflateHmBridge.lv_fin. destruct (InflateHmBridge.lv_so fl w a) as [s'|] eqn:ES.
  - exact (leave_some fl w a s' ES E P RT).
  - exact (leave_none w P).
Qed.

Lemma BAD_tail : forall St (hooks : ZIface.zhooks St) (fl : Z) (w : InflateState.iw) (hd : GzHeader.gz_header) (g : St)
    (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header) (g' : St),
  InflateState.is_mode (InflateState.w_s w) = InflateState.BAD -> InflateState.ir_put (InflateState.w_r w) = 0 ->
  ZIface.sbind (InflateHead.inf_leave_h hooks fl
                  (InflateState.wset_r w (InflateState.irset_ret (InflateState.w_r w) ZIface.Z_DATA_ERROR)))
    (fun r : InflateState.inflate_state * ZIface.ZRet => ZIface.sret (r, hd)) g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks fl w hd g st' zr hd' g' E WP H.
  unfold ZIface.sbind in H.
  destruct (InflateHead.inf_leave_h hooks fl _ g) as [[x g1]| | |] eqn:EL; cbn [Prog.mbind] in H; try discriminate.
  unfold ZIface.sret in H. cbn [fst snd] in H. injection H as E1 E2 E3. subst x g1 hd'.
  exact (leave_concl St hooks fl _ g (st', zr) g' EL E WP eq_refl).
Qed.

Lemma deadR_BAD : forall St (hooks : ZIface.zhooks St) st zc fl hd g st' zr hd' g',
  InflateState.is_mode st = InflateState.BAD -> 0 <= ZIface.zc_avail_out zc ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' E R H.
  assert (C : Inflate.inflateStateCheck st = false)
    by (apply (mode_check st _ E); unfold InflateState.HEAD, InflateState.BAD, InflateState.SYNC; lia).
  assert (T : (InflateState.is_mode st =? InflateState.TYPE) = false) by (rewrite E; reflexivity).
  rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 hooks st zc fl hd C) in H.
  destruct (went_fields st zc T) as (WS & WC & WP). pose proof (went_fuel st zc T R) as F.
  set (w0 := InflateHmBridge.went st zc) in *. clearbody w0. rewrite <- WS in E.
  rewrite (loop_first_leave InflateState.ivar_16 fl (w0, hd) _ F (dh_BAD InflateState.ivar_16 fl w0 hd E)) in H.
  cbv beta iota in H. exact (BAD_tail St hooks fl w0 hd g st' zr hd' g' E WP H).
Qed.

Lemma deadR_MEM : forall St (hooks : ZIface.zhooks St) st zc fl hd g st' zr hd' g',
  InflateState.is_mode st = InflateState.MEM -> 0 <= ZIface.zc_avail_out zc ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' E R H.
  assert (C : Inflate.inflateStateCheck st = false)
    by (apply (mode_check st _ E); unfold InflateState.HEAD, InflateState.MEM, InflateState.SYNC; lia).
  assert (T : (InflateState.is_mode st =? InflateState.TYPE) = false) by (rewrite E; reflexivity).
  rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 hooks st zc fl hd C) in H.
  destruct (went_fields st zc T) as (WS & WC & WP). pose proof (went_fuel st zc T R) as F.
  set (w0 := InflateHmBridge.went st zc) in *. clearbody w0. rewrite <- WS in E.
  rewrite (loop_first_ret InflateState.ivar_16 fl (w0, hd) _ _ F (dh_MEM InflateState.ivar_16 fl w0 hd E)) in H.
  cbv beta iota in H. unfold ZIface.sret in H. injection H as E1 E2 E3 E4. subst st' zr.
  split; [cbn; rewrite WC; reflexivity|]. split; [apply deadst_of; right; left; exact E|]. cbn. right; left; reflexivity.
Qed.

Lemma deadR_SYNC : forall St (hooks : ZIface.zhooks St) st zc fl hd g st' zr hd' g',
  InflateState.is_mode st = InflateState.SYNC -> 0 <= ZIface.zc_avail_out zc ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' E R H.
  assert (C : Inflate.inflateStateCheck st = false)
    by (apply (mode_check st _ E); unfold InflateState.HEAD, InflateState.SYNC; lia).
  assert (T : (InflateState.is_mode st =? InflateState.TYPE) = false) by (rewrite E; reflexivity).
  rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 hooks st zc fl hd C) in H.
  destruct (went_fields st zc T) as (WS & WC & WP). pose proof (went_fuel st zc T R) as F.
  set (w0 := InflateHmBridge.went st zc) in *. clearbody w0. rewrite <- WS in E.
  rewrite (loop_first_ret InflateState.ivar_16 fl (w0, hd) _ _ F (dh_SYNC InflateState.ivar_16 fl w0 hd E)) in H.
  cbv beta iota in H. unfold ZIface.sret in H. injection H as E1 E2 E3 E4. subst st' zr.
  split; [cbn; rewrite WC; reflexivity|]. split; [apply deadst_of; right; right; left; exact E|].
  cbn. right; right; left; reflexivity.
Qed.

Lemma deadR_DICT : forall St (hooks : ZIface.zhooks St) st zc fl hd g st' zr hd' g',
  InflateState.is_mode st = InflateState.DICT -> InflateState.is_havedict st = 0 -> 0 <= ZIface.zc_avail_out zc ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
  deadR_concl st' zr.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' E HD R H.
  assert (C : Inflate.inflateStateCheck st = false)
    by (apply (mode_check st _ E); unfold InflateState.HEAD, InflateState.DICT, InflateState.SYNC; lia).
  assert (T : (InflateState.is_mode st =? InflateState.TYPE) = false) by (rewrite E; reflexivity).
  rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 hooks st zc fl hd C) in H.
  destruct (went_fields st zc T) as (WS & WC & WP). pose proof (went_fuel st zc T R) as F.
  set (w0 := InflateHmBridge.went st zc) in *. clearbody w0. rewrite <- WS in E, HD.
  destruct (dh_DICT InflateState.ivar_16 fl w0 hd E HD) as (w' & A & M & HD' & N).
  rewrite (loop_first_ret InflateState.ivar_16 fl (w0, hd) _ _ F A) in H.
  cbv beta iota in H. unfold ZIface.sret in H. injection H as E1 E2 E3 E4. subst st' zr.
  split; [cbn; rewrite N, WP; reflexivity|]. split; [apply deadst_of; right; right; right; auto|].
  cbn. right; right; right; left; reflexivity.
Qed.

Lemma gz_inflate_hm_deadR : GzReadDeadS.gz_inflate_hm_deadR_stmt.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' D R H.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  - exact (deadR_check St hooks st zc fl hd g st' zr hd' g' C H).
  - destruct (deadst_cases st D C) as [E|[E|[E|[E HD]]]].
    + exact (deadR_BAD St hooks st zc fl hd g st' zr hd' g' E R H).
    + exact (deadR_MEM St hooks st zc fl hd g st' zr hd' g' E R H).
    + exact (deadR_SYNC St hooks st zc fl hd g st' zr hd' g' E R H).
    + exact (deadR_DICT St hooks st zc fl hd g st' zr hd' g' E HD R H).
Qed.
