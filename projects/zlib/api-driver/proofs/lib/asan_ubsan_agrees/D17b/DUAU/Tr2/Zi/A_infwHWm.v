(* g-residue (inflate() G6 case H-W, the model side,           ): case W's result facts at a header record
   (is_head ist <> 0). A_infwWDm.w_deny_factsA and A_infwWGm.w_grant_factsA read is_head ist = 0 only for
   InflateResFacts.infl_res_facts_car; here that is applied at the head-erased state iset_head ist 0 and carried back
   by InflatePHead.inflate_p_head (the head does not reach the result record). The head conjunct of w_deny_factsA is
   dropped (case H-W reads the head off the srep twin). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts
  InflateHmBridge InflateCarDef InflateInvCall InflateCarInflate InflateResFacts InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWGm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflateIeq16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.

(** infl_res_facts_car at any head *)
Lemma res_facts_carH : forall a ist zc flush,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateResFacts.res_facts (zlength (zc_input zc)) (zc_avail_out zc)
    (snd (fst (HarnessFacts.inflate_p ivar_16 a ist zc flush))).
Proof.
  intros a ist zc flush CARi ZC N4.
  assert (CAR0 : InflateCarDef.CAR (iset_head ist 0)) by exact CARi.
  pose proof (InflateResFacts.infl_res_facts_car a (iset_head ist 0) zc flush CAR0 eq_refl ZC N4) as RF.
  rewrite (InflatePHead.inflate_p_head ivar_16 a ist zc flush 0) in RF.
  destruct (HarnessFacts.inflate_p ivar_16 a ist zc flush) as [[sx zx] ax]. exact RF.
Qed.

(** A_infwWDm.w_deny_factsA without is_head ist = 0 and without its head conjunct *)
Lemma w_deny_factsAh : forall (req garb : Z -> Z -> Z) ist zc flush hd wh wp hd1 (rq : Z),
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  InflateCarDef.CAR (iset_mode (fst (HB.lv_pre wh)) MEM)
  /\ InflateResFacts.res_facts (zlength (zc_input zc)) (zc_avail_out zc)
       (zret_of_icall (snd (HB.lv_pre wh)) Z_MEM_ERROR)
  /\ ZiInflHmU.ibw (iset_mode (fst (HB.lv_pre wh)) MEM) = ZiInflHmU.ibw ist.
Proof.
  intros req garb ist zc flush hd wh wp hd1 rq CARi ZC N4 Hc G ELp SRL NN WN EALL.
  assert (NH : HB.lv_need flush wh = true).
  { destruct SRL as [-> | (l & -> & _ & _)]; [| rewrite HB.lv_need_len]; rewrite (HB.lv_need_eq flush wp G); exact NN. }
  assert (SN : HB.lv_so flush wh None = None).
  { unfold HB.lv_so. rewrite NH.
    destruct (is_window_blk (fst (HB.lv_pre wh))) eqn:EW; [| reflexivity].
    exfalso. destruct (HB.lv_pre_fields wh) as (_ & _ & Ewb & _). rewrite Ewb in EW.
    assert (X : is_window_blk (w_s (RESTORE wh)) = is_window_blk (w_s (RESTORE wp))).
    { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl, RESTORE. destruct wp; reflexivity. }
    rewrite X, WN in EW. discriminate EW. }
  split.
  - (* the carrier: the run at a hooks' state that denies *)
    set (gd := mkG 0 (-1) [] []).
    assert (HA : A_infwWm.HW.hk_ans garb gd = None) by reflexivity.
    pose proof (EALL gd) as E. rewrite HA, SN in E. cbn [HB.lv_fin] in E.
    exact (InflateCarInflate.car_inflate ivar_16 (hooksD req garb) ist zc flush hd gd _ _ eq_refl ZC N4 E CARi).
  - assert (ESN : snd (HB.lv_pre wh) = snd (HB.lv_pre wp))
      by (destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity | rewrite HB.lv_pre_len; reflexivity]).
    split.
    + (* the ranges: the grant's result has the same z_stream and output *)
      set (a := Some (Z.to_N 0, garb 0)).
      assert (NN' : HB.lv_so flush wp a <> None).
      { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
        destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
      assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 a ist zc flush))
                    = zret_of_icall (snd (HB.lv_pre wp)) (HB.lv_ret flush wp)).
      { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota.
        rewrite <- (HB.leave_same flush wp _ G NN').
        destruct (HB.lv_so flush wp _) as [s'|]; [reflexivity | exfalso; exact (NN' eq_refl)]. }
      pose proof (res_facts_carH a ist zc flush CARi ZC N4) as RF.
      rewrite ERM in RF. rewrite ESN.
      unfold InflateResFacts.res_facts in *. unfold zret_of_icall in *. cbn [zr_strm zr_rc zr_consumed zr_output] in *.
      destruct RF as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      split; [unfold Z_MEM_ERROR; lia|]. split; [exact A6|]. split; [exact A7 | exact A8].
    + (* the blocks and the window: kept by the loop (inf_loop_ibw), the leave and the MEM mode *)
      assert (ELP : forall w, ZiInflHmU.ibw (fst (HB.lv_pre w)) = ZiInflHmU.ibw (w_s w)).
      { intros [s c r]. unfold HB.lv_pre, RESTORE. cbv zeta. cbn [w_s w_c w_r].
        destruct (_ && _); cbn [fst]; destruct s; reflexivity. }
      rewrite ZiInflHmU.iw_mode, ELP.
      assert (EWH : ZiInflHmU.ibw (w_s wh) = ZiInflHmU.ibw (w_s wp)).
      { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl. cbn [w_s]. apply ZiInflHmU.iw_length. }
      rewrite EWH.
      pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (HB.went ist zc)) as K. rewrite ELp in K. cbn [snd] in K.
      rewrite K. apply ZiInflHmU.ibw_went.
Qed.

(** A_infwWGm.w_grant_factsA without is_head ist = 0 *)
Lemma w_grant_factsAh : forall (req garb : Z -> Z -> Z) ist zc flush hd wh wp hd1 (rq t : Z) so1,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  InflateCarDef.CAR (fst (fst X))
  /\ InflateResFacts.res_facts (zlength (zc_input zc)) (zc_avail_out zc) (snd (fst X)).
Proof.
  intros req garb ist zc flush hd wh wp hd1 rq t so1 CARi ZC N4 Hc G ELp SRL EALL. cbv zeta.
  unfold A_infwWm.kfWA. cbv beta iota.
  set (a := Some (Z.to_N t, garb t)).
  split.
  - (* the carrier: the run at a hooks' state that grants block t *)
    set (gg := mkG t 0 [] []).
    assert (HA : A_infwWm.HW.hk_ans garb gg = a).
    { unfold A_infwWm.HW.hk_ans, gg. cbn [zg_sched32 zg_cfg zg_tick].
      assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit 0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.lengthN].
        destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
        replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
      rewrite AB. reflexivity. }
    pose proof (EALL gg) as E. rewrite HA in E.
    exact (InflateCarInflate.car_inflate ivar_16 (hooksD req garb) ist zc flush hd gg _ _ eq_refl ZC N4 E CARi).
  - (* the ranges: inflate_p at the same answer has the same z_stream and output *)
    assert (NN' : HB.lv_so flush wp a <> None).
    { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
      destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
    assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 a ist zc flush)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota.
      rewrite <- (HB.leave_same flush wp a G NN'). reflexivity. }
    pose proof (res_facts_carH a ist zc flush CARi ZC N4) as RF. rewrite ERM in RF.
    assert (ESN : snd (HB.lv_fin flush wh (HB.lv_so flush wh a)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|].
      rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
      cbn [option_map]. rewrite HB.lv_fin_len_some. reflexivity. }
    rewrite ESN. exact RF.
Qed.

(** A_infwWGm.w_grant_modelA at a header record: the twin's leave state is SEQ-tied at any length l that the granted
    result's live length (or its NAME / COMMENT header length) names (            's A_infwH.SEQ_relenA in place of
    the head-0 dead-length argument) *)
Lemma w_grant_modelAh : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.icv) ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 l,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  ir_in r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) b g') (ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))
            (ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  (InflateIeq.live_length (fst (fst X)) = true \/ InflateIeq.hlen_live (is_mode (fst (fst X))) = true ->
   l = is_length (fst (fst X))) ->
  InflateIeq.SEQ (fst (fst X))
    (iset_length (HarnessFacts.uw_core (HarnessFacts.uw_fresh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0)
                                          (Z.to_N t) g)
                    (ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0)) l)
  /\ snd (fst X) = zret_of_icall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.retv v flush r0)
  /\ snd X = hd1.
Proof.
  intros v ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 l CARi ZC N4 SQ Hc G ELp SRL NN WN HI HO EGT. cbv zeta.
  intros LT.
  set (a1 := Some (Z.to_N t, garb t)) in *.
  unfold A_infwWm.kfWA in *. cbv beta iota in *. fold a1 in LT |- *.
  (* (C) the outer pair of kfWA's value, projected by a rewrite: LT and the goal then name
     `HB.lv_fin flush wh ..` itself; left as `fst (HB.lv_fin .., hd1)`, LT met SEQ_relenA's premise in the costly
     direction (the kernel unfolds the right head, lv_fin) *)
  assert (FQ : forall (p : inflate_state * ZRet) (q : GzHeader.gz_header), fst (p, q) = p) by reflexivity.
  rewrite FQ in LT |- *.
  (* the hooked leave asks and is granted: lv_so is Some *)
  assert (NN' : HB.lv_so flush wp a1 <> None).
  { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
    destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
  (* the model's grant is inflate_p's at a1 (leave_same), up to a dead length *)
  assert (ERM : fst (HarnessFacts.inflate_p ivar_16 a1 ist zc flush) = HB.lv_fin flush wp (HB.lv_so flush wp a1)).
  { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota. symmetry.
    exact (HB.leave_same flush wp a1 G NN'). }
  assert (BR : HB.brel (HB.lv_fin flush wh (HB.lv_so flush wh a1)) (HB.lv_fin flush wp (HB.lv_so flush wp a1))).
  { destruct SRL as [-> | (l' & -> & DW & Ll)]; [apply HB.brel_refl|].
    rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a1) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
    cbn [option_map]. rewrite HB.lv_fin_len_some. cbn [HB.lv_fin snd].
    apply HB.brel_len. right. split; [| exact Ll].
    apply HB.dead_live. rewrite (HB.lv_so_mode flush wp a1 s' ES). exact (proj1 DW). }
  (* the twin's grant at the machine's garbage: leave_tail after the window, the tail commuted through *)
  pose proof (EGT (Z.to_N t) g) as EG.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.leave_tail_eq v flush _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (A_infwWGm.uw_sL_commW (Z.to_N t) g (ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0)) (ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))) v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  (* the two grants carry the same block (SEQ_INFL16G) *)
  destruct (InflateIeq16.SEQ_INFL16G a1 (Some (Z.to_N t, g)) ist sT zc flush eq_refl CARi ZC N4 SQ)
    as (_ & (ZEQ & SQR) & EDT).
  (* (C) the conversion cure (the statement is untouched; the same as in A_infwWGm's
     w_grant_modelA): the laid line was `rewrite ERM, EG in ZEQ, SQR, EDT. cbn [fst snd] in ZEQ, SQR, EDT.`: the cbn
     leaves no trace in the term, so at Qed the kernel met `fst (uw_core .., zret ..)` against `uw_core ..` where
     SQR is used and unfolded uw_core over the whole state. The two components of EG are made by terms (f_equal,
     then the local projection equations FP / SP on variables) and rewritten in *)
  assert (FP : forall (p : inflate_state) (q : ZRet), fst (p, q) = p) by reflexivity.
  assert (SP : forall (p : inflate_state) (q : ZRet), snd (p, q) = q) by reflexivity.
  pose proof (eq_trans (f_equal fst EG) (FP _ _)) as EGs.
  pose proof (eq_trans (f_equal snd EG) (SP _ _)) as EGz.
  rewrite EGs in SQR. rewrite EGz in ZEQ, EDT. rewrite ERM in ZEQ, SQR, EDT.
  pose proof (A_infwH.SEQ_relenA _ _ _ l BR SQR LT) as SQJ.
  split; [exact SQJ|]. split; [| reflexivity].
  destruct BR as (_ & _ & _ & BRz). rewrite BRz.
  symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT).
Qed.

(** ** updatewindow's fresh window and copy against a state's length and head (A_infwWGm's setter method) *)
Lemma len_wsizeH : forall s t v, iset_wsize (iset_length s t) v = iset_length (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma len_whaveH : forall s t v, iset_whave (iset_length s t) v = iset_length (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma len_wnextH : forall s t v, iset_wnext (iset_length s t) v = iset_length (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma len_windowH : forall s t v, iset_window (iset_length s t) v = iset_length (iset_window s v) t.
Proof. reflexivity. Qed.
Lemma len_is_wsizeH : forall s t, is_wsize (iset_length s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma len_is_wbitsH : forall s t, is_wbits (iset_length s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma len_is_whaveH : forall s t, is_whave (iset_length s t) = is_whave s. Proof. reflexivity. Qed.
Lemma len_is_wnextH : forall s t, is_wnext (iset_length s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma len_is_windowH : forall s t, is_window (iset_length s t) = is_window s. Proof. reflexivity. Qed.
Create HintDb lendb.
#[local] Hint Rewrite len_wsizeH len_whaveH len_wnextH len_windowH len_is_wsizeH len_is_wbitsH len_is_whaveH
  len_is_wnextH len_is_windowH : lendb.
Lemma hd_wsizeH : forall s t v, iset_wsize (iset_head s t) v = iset_head (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma hd_whaveH : forall s t v, iset_whave (iset_head s t) v = iset_head (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma hd_wnextH : forall s t v, iset_wnext (iset_head s t) v = iset_head (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma hd_windowH : forall s t v, iset_window (iset_head s t) v = iset_head (iset_window s v) t. Proof. reflexivity. Qed.
Lemma hd_is_wsizeH : forall s t, is_wsize (iset_head s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma hd_is_wbitsH : forall s t, is_wbits (iset_head s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma hd_is_whaveH : forall s t, is_whave (iset_head s t) = is_whave s. Proof. reflexivity. Qed.
Lemma hd_is_wnextH : forall s t, is_wnext (iset_head s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma hd_is_windowH : forall s t, is_window (iset_head s t) = is_window s. Proof. reflexivity. Qed.
Create HintDb hddb.
#[local] Hint Rewrite hd_wsizeH hd_whaveH hd_wnextH hd_windowH hd_is_wsizeH hd_is_wbitsH hd_is_whaveH
  hd_is_wnextH hd_is_windowH : hddb.

Local Ltac lencbn := cbn [iset_length iset_wsize iset_whave iset_wnext iset_window is_wsize is_wbits is_whave is_wnext is_window].
Local Ltac hdcbn := cbn [iset_head iset_wsize iset_whave iset_wnext iset_window is_wsize is_wbits is_whave is_wnext is_window].
Lemma uw_core_lenH : forall s t src e cp,
  HarnessFacts.uw_core (iset_length s t) src e cp = iset_length (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. unfold HarnessFacts.uw_core. cbv zeta. lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try lencbn.
  all: reflexivity.
Qed.

Lemma uw_core_headH : forall s t src e cp,
  HarnessFacts.uw_core (iset_head s t) src e cp = iset_head (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. unfold HarnessFacts.uw_core. cbv zeta. hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: try (match goal with |- context [if ?c then _ else _] => lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: try hdcbn.
  all: reflexivity.
Qed.

Lemma uw_fresh_lenH : forall s b g t,
  HarnessFacts.uw_fresh (iset_length s t) b g = iset_length (HarnessFacts.uw_fresh s b g) t.
Proof. reflexivity. Qed.

Lemma uw_fresh_headH : forall s b g t,
  HarnessFacts.uw_fresh (iset_head s t) b g = iset_head (HarnessFacts.uw_fresh s b g) t.
Proof. reflexivity. Qed.

(** the leave's state and record at a head *)
Lemma sR_headH : forall s r h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR (iset_head s h) r = iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) h.
Proof. reflexivity. Qed.

Lemma sL_headH : forall s c r h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (iset_head s h) c r = iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s c r) h.
Proof.
  intros s c r h. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd (iset_head s h) r) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r).
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA (iset_head s h) c r) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r); reflexivity.
Qed.

Lemma head_lenH : forall s h l, iset_head (iset_length s l) h = iset_length (iset_head s h) l. Proof. reflexivity. Qed.

Lemma cL_headH : forall v s c r h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL v (iset_head s h) c r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL v s c r.
Proof.
  intros v s c r h. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd (iset_head s h) r) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r).
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA (iset_head s h) c r) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r).
  rewrite sL_headH. reflexivity.
Qed.

Lemma ibw_headH : forall s h, ZiInflHmU.ibw (iset_head s h) = ZiInflHmU.ibw s.
Proof. intros [] h; reflexivity. Qed.

(** the ranges at another length (in range) and at another head *)
Lemma isk_rangesA_lenH : forall s l, ZiRepA.isk_rangesA s -> 0 <= l < 2 ^ 32 -> ZiRepA.isk_rangesA (iset_length s l).
Proof.
  intros s l H HL. unfold ZiRepA.isk_rangesA in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & _ & A16 & A17 & A18 & A19
                 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28 & A29 & A30 & A31 & A32 & A33 & A34 & A35).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. split; [exact A10|].
  split; [exact A11|]. split; [exact A12|]. split; [exact A13|]. split; [exact A14|]. split; [exact HL|].
  split; [exact A16|]. split; [exact A17|]. split; [exact A18|]. split; [exact A19|]. split; [exact A20|].
  split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|].
  split; [exact A26|]. split; [exact A27|]. split; [exact A28|]. split; [exact A29|]. split; [exact A30|].
  split; [exact A31|]. split; [exact A32|]. split; [exact A33|]. split; [exact A34|]. exact A35.
Qed.
