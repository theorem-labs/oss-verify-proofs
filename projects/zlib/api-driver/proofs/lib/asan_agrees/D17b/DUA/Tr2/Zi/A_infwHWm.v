(*            (shared C5               , rules               ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (inflate() G6 case H-W, the model side,           ): case W's result facts at a header record
   (is_head ist <> 0). A_infwWDm.w_deny_factsA and A_infwWGm.w_grant_factsA read is_head ist = 0 only for
   InflateResFacts.infl_res_facts_car; here that is applied at the head-erased state iset_head ist 0 and carried back
   by InflatePHead.inflate_p_head (the head does not reach the result record). The head conjunct of w_deny_factsA is
   dropped (case H-W reads the head off the srep twin). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts
  InflateHmBridge InflateCarDef InflateInvCall InflateCarInflate InflateResFacts InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWGm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateIeq InflateIeq16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_infwHWm () := KReplay.lz_vm "##Q,I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tLe6ZIface3arrC!t:+4Init5Logic8eq_ind_rC!u`r8is_wbitsI!tE72eq!us/!s@$9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3leb!t~xsize!tD=eq!tDt;iset_lengthK!xz?1!tHs:!tH$whave!t%znext!t%z!wn$!|'l5shl32!wE@!sD>8positive03!y4ywindow!uem8arr_bli!wct9is!t{'!|R<subC!~U<negb!u^m6wrap32!#3L=t!#3Lx!{_w!t#$!}c$!uE<add!x@w!#4K2!#7l11C<!tBT4D17b3DUA3Tr22Zi9A_infwHWm:len!u^%H!s~p=len_!#80&!t%z!u+~next!t%q>!t%'!}f$H!x3v!u&u;!s~$!u#|!y1~bitsH!}SgHarnessFacts7uw_core!~Svet_hea!#3Us7is!s~%!w'o9hd!}2w<hd!#37y!t$'!u&}!}1u=!t$&!}3v!x-$!u$u:hd!t}}!y'}bitsH".
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateHmBridge.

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
      assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit 0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslBytes.lengthN].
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
Lemma w_grant_modelAh : forall (v : InflCtx6.icv) ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 l,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR s0 r0) b g') (ic_outbuf (Infl6B.cR c0 r0))
            (ic_next_out (Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
         (Infl6B.cR c0 r0) r0) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  (InflateIeq.live_length (fst (fst X)) = true \/ InflateIeq.hlen_live (is_mode (fst (fst X))) = true ->
   l = is_length (fst (fst X))) ->
  InflateIeq.SEQ (fst (fst X))
    (iset_length (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
                                          (Z.to_N t) g)
                    (ic_outbuf (Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0)) l)
  /\ snd (fst X) = zret_of_icall (Infl6C.cL v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Infl6B.retv v flush r0)
  /\ snd X = hd1.
Proof.
  intros v ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 l CARi ZC N4 SQ Hc G ELp SRL NN WN HI HO EGT. cbv zeta.
  intros LT.
  set (a1 := Some (Z.to_N t, garb t)) in *.
  unfold A_infwWm.kfWA in *. cbv beta iota in *. fold a1 in LT |- *.
  (* (C) (                 ) the outer pair of kfWA's value, projected by a rewrite: LT and the goal then name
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
  destruct (Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (Infl6C.leave_tail_eq v flush _ (Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (A_infwWGm.uw_sL_commW (Z.to_N t) g (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))) v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  (* the two grants carry the same block (SEQ_INFL16G) *)
  destruct (InflateIeq16.SEQ_INFL16G a1 (Some (Z.to_N t, g)) ist sT zc flush eq_refl CARi ZC N4 SQ)
    as (_ & (ZEQ & SQR) & EDT).
  (* (C) the conversion cure (                 ; the statement is untouched; the same as in A_infwWGm's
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

Lemma uw_core_lenH : forall s t src e cp,
  HarnessFacts.uw_core (iset_length s t) src e cp = iset_length (HarnessFacts.uw_core s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwHWm ()) [] "#'aGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g001PS11g001nS12Q11Q!s4$3<S13!s1&ZS14f4O!s@&53S15Q!sa$5MS16!s1&mS17g006JS18Q!s<'7cS19Q18g008@S1:f5f4O2S1;O1S1<g009\S1=O2g00::S1>g00;US1?g00=0S1@Q1;g00>KS1Ag00?[S1Bg00@9S1CO1f0O2O2Q1=!s'+;n010!s#$2!uV%DO1S1Ef1O2Q1>Q!s~$@^S1FQ1Dg00B:S1G!uK%CMS1HQ!sV%IQ1=f3g00DgS1Jf2Q1EO!s'$6O2S1K!t:&8Q1KO!t#$!ub&EDS1LQ19g00EbS1MQ1Jf1!sD$1g00G3S1Nf1Q!s>$Q1Eg00GPS1O!tB&PO2O1S1QO2f1Q1Q!u>01S1R!sE%S!tJ$O1!uC%Q1F!s%$DQ!u<$Q1IQ1Pf3Q1Jf2f1O2S1TQ1R!u+%U!sJ'HQ1UO1!uX$!sO$Q1SO!s'$!sM$V!s5&8Q1V!uS,Q1Ng00HiS1W!s7'9Q1O!tQ$UQ1Mg00JBS1X!s:$!t+$!t~$O2S1YO1!st$Y!st%?Q1Y!v^&Y!uZ-101S1ZO1S1[!sT$ZO!wx'Z!vO$XQ1[!s{+Q1Z!sa1!s4?Q1:!u%'7Q!zW'!u5$8f5!u~$O2S1\!vo'@f5Q1AQ1BQ1CO1Q14f5!u>%]!z#/S1^f5!z%3_O1S1`!z%,!wa$_!w=-!sG$a!w@/`O!s'$!w@$b!ym,b!w@/L!t{$!yc/Q!y^/`!w:$!t%$c!y:%d!yY%d!tn3e!sE%f!yY8!tv+aQ1cf3Q1TQ1e!tg%g!u9-g!yP1fO!s'$!sM$h!s5&8Q1h!yP0Q!yK6g!xD'O!sz&e!yF'i!yF&i!yF+i!v7&i!yF3jO1S1k!sT$j!yF+j!t$'k!s{+Q1j!yFM!#4M$lO3i201zpB0120Q13!uw$8!#5Z%Q15!uE$!ym6f0!t|&!ye&Q1;Q!yR1!#4S5mO1S1n!yP2m!w=-!sG$o!w@/nO!s'$!w@$p!yP,p!yPNn!wD$!t%$q!y1%r!yP%r!#4'2s!sE%t!yP8!tv+oQ1q!yP&s!tg%u!u9-u!yP1tO!s'$!sM$v!s5&8Q1v!yPDu!yP-!sz$s!yP'w!yP&w!yP+w!v7&w!yP3xO1S1y!sT$x!yP+x!t$'y!s{+Q1x!#3pNlO3!yG-0Q1:Q1@f4!#3W14!t}%zO2S1{f3O2S1|!sT$!yk;!#4K%!yq&S1}!y^;~O1S20!y^2~!wK-!sG$!wN/20O!s'$6O2S2!z^'8Q22!y^M20!wR$!t%$3!y?$24!y^$24!tn225!sE%6!y^8!tv'21Q23!y^%25!tg%7!u9,27!y^026O!s'$!sM$8!s5%18Q28!y^C27!y^,!sz$!tk%O2S29!y^%29!y^'29!v7%29!y^22:O1S2;!sT$:!y^'2:!t$&2;!s{+Q2:!y^Ri211i!yc$1!yc-?Q1{!xs%2<!yP$2=!yPD!#4@'!yE32>O1S2?!yE12>!w2-!sG$@!w5/?O!s'$!w5$A!yE,A!yEN?!w9$!t%$B!x~%C!yE%C!tn3D!sE%E!yE7!tv+2@Q2B!yE&D!tg%F!u9-F!yE1EO!s'$!sM$G!s5%18Q2G!yEDF!yE-FO1Q!tk%O2S2H!yE&H!yE+H!yE&H!yE3IO1S2J!sT$I!yE+I!yE'J!s{+Q2I!#3}V!y@/>Q2<!y@&Kf3O2!y=Af0!y56LO1S2M!y52L!vz-!sG$N!v}/MO!s'$!v}$O!y5,O!y5NM!w%$!t%$!#G9$2!#G9$2Q!tn3!#G9$2!#G97!tv+2NQ2P!y5&!#G0$2T!u9-T!y51SO!s'$!sM$U!s5%18Q2U!y5DT!y5-TO1Q2!#F~&2V!y5&V!y5+V!y5&V!y53WO1S2X!sT$W!y5+W!y5'X!s{+Q2W!y5Z9!#@R'!y0$Y!u>$6!y/;f!ya'1?Q1@f6!#:f16O1!#N=0S2Zf5O2S2[Q1:f6!s2%\!w}3]O1S2^f2!ym0]!wZ-!sG$_Q1=f4Q1Jf3Q2^O2Q2^!w]%`!ym,`!ym:2!ym,2!ym'^!wa$!t%$a!yN%bO2f2Q2b!tn01S2!#Gl$2d!ym8!tv'2_Q2a!tn&f2O2S2eQ2c!tp%f!uB-f!yv%!u?'dO2Q2d!sM%g!s5%18Q2g!yvDf!yv-fO1Q!tt%O2S2h!yv&h!yv+h!yv&h!yv3iO1S2j!sT$i!yv+i!yv'j!s{+Q2i!yvO:!yP82Zf6!xi3kO1S2l!xi2k!vM-!sG$m!vP/lO2Q2l!vP%n!xi,n!xiNl!vT$!t%$o!xJ%p!xi%p!tn3!#G,$2r!xi8!tv'2mQ2of4Q2eQ2q!tg%s!u9-s!x`1rO2Q2r!sM%t!s5%18Q2t!x`Ds!x`-sO1Q!tk%O2S2u!x`&u!x`+u!x`&u!x`3vO1S2w!sT$v!x`+v!x`'w!s{+Q2v!x`Mf5O2O3f!#Fc$2Q1HQ1^O1S2x!s4$!#3Q32[O1S2y!|4%z!xg-[!vT%f0!vN/yO2S2{Q2y!vQ%|!xa,|!xaNy!vU$!tG$}!xB%~!xa%~!xa230!sE$31!xa8!tp,2}!x`%3!#GQ$32!x`,32!x`031O2Q31!sM%!s5&18Q33!x`C32!x`,!sz$!tj%O2S34!x`%34!x`'34!v6%34!x`235O1S36!sT$5!x`'35!t$&36!s{+Q35!~B]2ZO1S37!xA$38!xA-Z!{o-!sJ$9!v8/7O2Q37!v8%:!#9$$3;!ty$:O1S3<!xMK37!xM$!t/$!w|$S3>O2S3?f2Q3>!xP3@!sH%!#F+$O1S3B!xS1!u&'39Q3=!xT&@O6S3CO2S3D!xW-D!xW1AO2S3EQ3A!uH%F!s8&G!uH$F!x$%H!x`@D!x`-DO1Q!tz%O2S3IO1S3J!sp$I!s8%K!sX$I!vU&LQ3!#DQ1S3MO1S3N!sZ$M!xi+M!xi'N!t++Q3M!x[?S3O!~N5S3PO3i221apB0122!#X`&O!~Z%3Q!s4$!~Z-!~H7Q!x}'!~?,3R!~?+3R!~?Of!}o&S!~6$3S!xd3T!sE%U!~6?Q39f0!x`&T!t]%V!x]-V!x]1UO2Q3U!sM%W!s5%18Q3W!~6DV!xT-VO1Q!tj%O2S3X!~6&X!~6+X!~6&X!wZ3YO1S3Z!sT$Y!xK+Y!xK'Z!s{+Q3Y!~6N3P!#WX/!#Y6$!x?$[!x?317f0!~O%\!xH>1Jf3f0O2S3]f!#6%%^!xP,^!xPLf0Q!~9'_!xP%_!xP3`!sE%a!xPB!~3,!#e>$3b!xQ-b!xQ1aO2Q3a!sM%c!s5%18Q3c!xQDb!xQ-bO1Q!tk%O2S3d!xQ&d!xQ+!#E/$Q3d!xQ3eO1S3f!sT$e!xQ+e!xQ'f!s{+Q3e!xQ]!#II$FQ1^!#@]&x!#Lo,3[O!s'$6S3gO2S3hf4O2S3i!s^$!x{-!#8C%}Q18f0!u_%j!sA'!#6]1[Q!#6G$!#Cm,3k!w='!#6=,lQ3A!w6&l!w6Dk!w6-k!#67/m!w6&m!w6+m!w6&m!w63nO1S3o!sT$n!w6+n!w6'o!#6-,n!w6J0!w6/1!w6<3Q!#dU%!#R[23[Q3Q!{=%pO2f1Q3!#Ey23qO6S3rO2S3s!wb%t!wb:?Q1:Q3:!#7c$u!}:,uO1S3vO2S3w!wx5f0!wl+f0!wk6x!wk,x!wkBf0!wj+!sq$!wi,y!wi&y!wi+y!wi&y!wi3zO1S3{!sT$z!wi+z!wi'{!wi-z!{yW!wi13!#I=,3tO1S3|!|%-!#4E$1Q3!#JC$3}O2S3~Q3}O6S40O2S4!#mQ$42!wW6!w24f0!vh'!|N%!{T?1:Q3D!x6$43!{^,43!vs+S4!tG$5!vv%4!#C~%?Q45!vv%4!#Cq1S46O1S47!sT$6!vv'46!t'&47!vv,46!sa38!vyU?Q3!#QJ$S49!vB%:!zs8f0Q3v!v&+!zU,!wd%!#Bh,!ur$!zZ24;!vA%<!za+4<O1S4!uw$!u'X41Q!xT$4>!u'%?!u'8!we$!tJ$!u3$S4@!u6/f0Q!tP^3!#Ok,!zP$4A!z>'4BO2S4C!th%D!th6!tV1!uI';!#E{$4E!u#$4!wZ$F!z;;!~a%!z`+}f0!#4<14GO1S4H!w3$G!~;$4I!ya$G!ya'H!ya-G!uk00!wYXC!y^$f4O2!uiB!uL=!vz'DQ!|E%J!yN%K!|L&KO1S4LO2S4Mf0Q4K!ui01S4NO1S4O!sQ$N!|I+N!uf'O!uf-N!#4Ab>Q49Q18Q3iO1S4P!un;f0!umB4M!v]'J!v]%!ug$Q!uS1!~;$RO1S4S!uS$R!uS+R!uS'S!uS-R!sa3T!uV<0!uV>>!t:$!{7$U!xF<!sR%3;!|o$!zw$!uf'f0Q!tG00!vwK3hQ4PO2g00J_S4VQ3hO1S4W!tM:f0!tD0!u3'E!|O$!|X%!uu2S4X!uxI3h!xP$!tM$YO2Q!tR<!sV':!#5z$4V!#S<$4Z!x>'[Q4!#JT1!sY$!y;,!#O>/0!#Zf&!tb-2Q1HQ3sO1S4\!#Zj238Q4[!ux3!#Cl$!#7@&!#Zg&!#7:,]!#73'1:Q4]f!#ue%!vQ8!u2=!uq-<O2Q4ZO2S4^Q!#Q^74_!uI&!#QY,4CO!$'<3!uF8!#Tj$1:Q3F!ty/S4`!|d619f0Q4LO2Q!|Y8aO1S4b!{E$a!|Y+a!|Y'b!|Y-a!u~?!v42!uU+!#No'O!wx&c!uXB!u::!#W11f0!#C/+4!#L&%1:Q4d!u~%!#K^%!#3S$d!#3S'Q4!#KX1S4fO1S4g!uu$f!uu+!#i<&4g!uu-f!uu_4Y!um6!|;-f0!yG&!}w1!v';!#Yi$1:Q3I!ug%!#jt%:Q3L!s7%iQ4!#jv24jO1S4k!ub$!$3N'4!$3N&4k!ub-!$3N1S4l!x\R8!#F#/4\!#Ew$!#E^%O2S4mO1S4n!v394^!u:%o!{^5f0!x8'!t`V!#@7,4c!#@/%O2S4pO1S4q!zV7!tP13H!tf%r!w[;!x4%!wA7!{a$t!wA$s!wA+!t[+t!wA-s!y}Z7Q3[f!uE$u!ta$!#v+/!#ux%!#5c$F!#5i&@f7!#v%17O!#v%24v!#FM,vO1S4wQ1=f5Q1Jf4!uF$!s;$xO2Q4x!xI%y!s=$!#ML$4V!s0&S4zf6O!#YK63!s:$1Q1Nf!#JU$JQ4xQ1O!t$&{!#Du$|O2f3Q4|!ux-000S4!#jU$4~!#YT%S5!#xZ-FQ1FQ!u8+4wQ4{!u0&f3O2S51Q4!zM%5!#jF,5!#jF%!uY&4~O2Q4~!sM%3!s5%18Q53!uL$54!uL/!#4`65!#jM,!t%$!u%%O2S5!#Lw%5!$BX$56!#4_%5!#L}$S57!t&%:Q55f6O2!yj258O1S59!sh$!$2e%>Q58!t<&59!t7+Q58!yjN!#:n&f0Q4z!uC&50Q54!u[656Q57Q5!#Nu25:O1S5;!th$!$35'5!$35&5;!th-!$35Mf6!#r,$g00L9S5<Q10Q4oO!#>=&4oQ4oO3eQ3?!{f5!z/0!u@%1f0f4!z-&1!#W1'@f8!{y28!{y45=O1!x<$=O1S5>!z5%?!zW25!#RP$5!#l='5B!zW35=!z3-!sr$CQ5>f6Q1J!$PL%5DQ5@!z8%E!sR-E!z_%!sO%Q5AO2Q5!#@W$5F!s5%18Q5!#lH$5Gf7!z_BE!z_-EO1Q5!#<G&5!$2Q%5H!s5%I!z_'!$2W$S5J!t&%:Q5Hf7!z_5KO1S5L!sh$K!xu+K!xu'L!t7+Q5K!zQHQ5BQ5G!zF7IQ5JQ5!$4625MO1S5N!tO$!#n$'5!#n$&5N!tO-!#n$?f7!#y?&!#4e-f!$>C$5O!xP+P!z75f!#4=3!z#+9!z#29!z#5Q!xc-QO1S5R!wk$!s1$Sf7Q1J!$-<%5Tf!$?%$5!$R],5!$R]%!sN%!u,&5!#D_$S5VO2S5WQ5V!s^%XQ5V!yO&X!x\%Yf8!yOBU!yO-UO1!#Ea&S5Z!yN&ZO1S5[O2S5\!yQ'Z!uQ&]f8O2S5^!yT$Z!s3%_!x-3`O1S5a!sq$`!x-+`!x-'a!t?'Q5`!#5%J5Y!yU7\Q5]Q5!$Ss1S5bO1S5c!tM$b!tM+!#ja&5c!tM,b!yT@8!yT&!#4a$!~c;!~['5Df4!wY%d!x9-d!~Q0!#4v%f4!x9%eO2S5fQ5!$Q~$5gQ5e!x9&gO1O2f7O2S5h!#6$'5hQ5hO3e!x8-d!x8-dO1!t#%O2S5!$Q\%5i!s5%j!{H5!vh/!{T&?!uU'!{Q':!{Q2:!{Q5!#k=,5kO1S5l!t[$!s1$mf8Q1Jf7f!uU$nf!$G,$5o!u'-oO!#8n$!tt$!$P6$S5qf9O2S5r!yz$p!s3%!#B=1S5tO1S5u!u[$t!xS+t!xS'u!s|'Q5t!#4D:!uw15qQ5p!t33vO1S5w!t3$!$-^'5!$-^&5w!t3,!$-]1f9!$-A,1Q1WQ5]O1S5x!#F'21Nf0!t,$r!t,+r!t,%f0!t+%S5yO2Q5r!u<A5qO1S5z!sq$q!vl%{!st$q!t{'z!su'|O2S5}Q5q!u%5S5~!#HM4!u0$60!u05Q5zf0!u'+5|!tu7!sw2!|U'5]!te'x!#5-%61O2S62!#4j$!#WE05{f0!t$10!t$/1!tY$xQ60O2S63!{P5!#7r/!{G1;!{G2;!{G464!{G,64O1S65Q1O!s1&6f9Q1Jf8!}`$67f!$,R$68!{G,68O!#9}$!uU$!$Nf$S6!#B1&1WQ6:!sG/;f:O2Q1:Q6:f:!#=/2!#5f-6;Q6!#Bb1f:!#4^25}!xC$6<!#3I'6<Q6<O3e!sJ&5r!#3c+rQ5rO3ei231bn0112301!t#%pB2123!w}$^Q61O2g00LSS6=Q5]f8Q61O3O6!y@$^O1S6>g00MkS6?!sE$O2O6!z_$!sB$@g00OFS6A!sB-!yj16@Q6>!yk&^!vE&6@!#7Y+^!{n;63Q62Q5]!#7k6e!}>-ZO1S6B!}><!#OL'5sQ!}0%s!}0BpO1S6C!sc$p!x4%D!sf$p!u4'C!}0&6EO2S6F!#3m3!wk%G!}025!$%X4NQ6C!}$+sQ6E!tm7!so2!}$+!$hv&6B!}$'HO2S6I!}$76Df0!t$10!t$/!}$$6BQ5[O2S6J!}$>69!{P-9!{P/K!{P+9!{PBKQ69!{PC6F!vc%L!{P,LQ6L!{P-s!{P,sQ5sO3e!{K<_Q6HO2Q6=Q5Zf8Q6H!{F+_O1S6MQ6?!#A1%!{A&!s=$NQ6A!s=-!w~2NQ6M!x#&_!wO'N!{<,_!{<<JQ6I!#@q3!{<&!u89!#=y8Q5jQ!#CQ%!$h~$S6O!#I|'i!#I|56PO1S6QQ18Q6P!{{'6P!u3'Q!#?R&Q6P!|/A!tM+6OQ5!$jB26RO1S6S!t4$!#m$'6!#m$&6S!t4,!#m#1!#IR$!uyE5PQ1!#VVA51f3!#7_$!$T$,6T!#VL/5OO2S6UQ5O!sP%V!s8$!u,$V!{7%W!#VOB6!$T2,6TO1!#KN$O2S6!$6e%6!#I7$6Y!wo&6!$6k$S6Z!#VN&6X!#VN56[O1S6\!sh$[!va+[!va'\!t6'Q6[!s`1!w};5PQ6W!u@66YQ6ZQ6!$8I26]O1S6^!tN$]!tN+!#=w&6^!tN,]!tN?!#U}$e!#\Q14|!#4Z$_!#Nk&6`!#3u=!#Hl+!#N@&5RQ5Sf7Q5!wC%J!}}$QO1Q5S!su%!$6L$6!$6s,6b!#N=6Q6!$TE$6cO2Q6!$SP$6dQ!s5$18Q6d!x&%e!#N;B6!$71,!t8$!s~%O2S6f!xu&fO1S6gO2S6h!xx'!$uj$S6if8O2S6!~%$6f!s3%k!wV3lO1S6m!sq$l!wV+l!wV'm!t@+Q6l!y#Hf0Q6e!x~7hQ6iQ6!#j~1S6nO1S6o!tN$!$4f'6!$4f&6o!tN-!$4f?!#N>SQ5!$fw$6p!x;-p!#N?6Q5?!x;%qO2Q6!$S'$6rQ!s5$18Q6rO!#N=&6!#9-+6sQ6s!#N=/6p!x:-pO1!s}&O2S6t!x:&t!s5%!#fY5!#N>=!#Mk'5lQ5mf8Q5n!z|-kO1Q5m!u6%v!u1%w!tV-wO1Q6v!tV'x!yO&y!#;f$z!yO$x!s3%{!x#3|O1S6}!u-$|!x#+|!x#'}!s}+Q6|!#8AEf0Q6yQ6!$tO1S6~O1S70!t4$~!t4+~!t4&70!t4-~!y#2!#Mk36iO1S71!#CS:6!$7:'6!$7:%f!t,'S72O2Q6z!u>A6yO1S73!sr$!#j+$74!su$y!t}'3!sv+5O2S76Q6y!u'5S77!#Mm4!u2%8!#Ck573!#Ck&6zQ75!tv7!sw2!#BM'!$^k&7!#3^&S7!tN$:!#Cl674f0!t%10!t%/1!tZ$1Q78O2S7;!{$5!#Mn4!#MC'65Q66f9Q67!zw,64O1Q6!#G1$7<!zw$7=!zw,7=O1Q7<!zw&7>!zw%7?!sH'WQ7?!sH0@!#Dp&7?!#Dp@7@Q7?!w\2!#Dp376!wp%A!~N+7AQ7A!#Dp+6z!~h,zQ6z!#Dp=6jQ79!#Dp$6if8Q79!#Dp&6jO1S7BQ6?!s@$!#Dp&!s=%CQ6A!s=-!y'2CQ7B!y+&!#xI&7C!#6J,j!{1;7;Q7:Q6i!#6\6!#M/,6fO1S7D!|Z<{!|Z+{Q!|K%{!|KBxO1S7E!sc$x!wy%F!sf$!%$V&7E!|K+GO2S7H!#333!wY%I!|K26g!|C7E!|C+{Q7G!tn7!so2!|C+!#~t&7D!|C+JO2S7K!|C8Ff0!t%10!t%/!|C%DQ6gO2S7L!|C>7>!{@->!{@0M!{@+>!{@BMQ7>!{@DH!ve%N!{@,NQ7N!{@-{!{@,{Q6{!{@?kQ7J!{@&ff8Q7J!{@+kO1S7O!{@$f!{@-!s=$P!{@$f!{@:PQ7O!x%&!$MN&7P!{@-k!{@<LQ7K!#?g3!#M3V6uQ!#BH%!%2b$S7Q!#M3&6t!#M357RO1S7SQ18Q7!#K}'7!#K}&7S!#>H'Q7R!|4A!tN+7QQ6!#c11S7TO1S7U!t5$T!t5+!#Jf&7U!t5-!$4[1!#M5J6`Q1!#M5CQ4|!#7U$!$\l,7V!#M6/6_O2Q6_!sM%W!s5%18Q7W!{8%X!#M3B7!$\s,!t%$!#Io$O2S7!%B?%7Y!s5%Z!wp&7!%BE$S7[!#M4&7Y!#M457\O1S7]!sh$\!va+\!va']!t7+Q7\!sa1!w~;6`Q7X!uB67ZQ7[Q7!%C|27^O1S7_!tO$^!tO+!#]q&7_!tO-^!tO?!#M6%!x@D3BQ!$-g73K!$-`77`O1S7a!tm$!#qb'7!#qb&7a!$-`+7!#qcC3Of5!ts>!$2B$p!#U%$Q6?!s2'6!sA'm!sA-!s2%6Q4PQ6?Q!$[/$O6Q4Ag00PaS7bQ!$V_$O6Q1OQ4DO1Q7bQ!$K7$O6Q3|g00R<S7c!sN-!$Lz$hQ4WO2S7dQ4Y!#4y$!s9$Q4Y!#4z$>Q7dQ4P!sA0P!sA'4?Q4U!sA%4>f4Q4U!s@+:!s[+49f4!sZ+?Q4D!zh$g00SXS7e!ts$Q1=!sE'3tQ4BO2Q7e!ty$Q4B!s_+2Q3}!s@%41f4Q3}!sZ+!%Db%7e!v9$!st+F!st$0!t;$U0S7f!sy&0!sE'1:Q1^f4O2S7gQ3rO2Q7f!s8$Q3r!sJ'7gQ3g!s@/g!#83&7gO1S7hQ6?!sl&!wD%!s=%iQ7b!s=-H!s=&jQ7c!s=-!#7#-7Q7h!%1507!%HZ&7j!$X%,7hO!s'$6O2S7k!#kc%8Q7k!zn%!ss%!%1,@7hQ7i!#=r$lO2f1Q7!#RZ-000S7!#Mi$7!$}[$O!$f-0!tf/7i!$^\$7m!t_%o!#5k,o!#5k$!u-'nO!s'$!sM$p!s5%18Q7!%FC/!#5d7!#uy,!sz$!tk%O2S7q!#5d%q!sj%?Q7q!xy&!#r-1S7rO1S7s!sT$!#sd'7!#sd%Q7s!s{+Q7r!~8?!#5^:4u!{]$9!|U%!wL/3}!vb14m!{-%4n!um>4pO1Q4q!uK%4!%Ii%4!#w827tO1S7u!uK$!#xE'7!#xE&7u!$=t'Q7t!uKM!z[$!#G3%2Q1H!%S?$!$~k7\O1S7vf2O2S7w!y:,2\!xt%f!$~k-7vO2S7xQ7!#TU$7y!zy,y!zy:2!zy,!$sR&7vQ1O!tG&z!zb%{O2f2Q7{!{%3!#^k$7}!{%7!tp-7z!$n0$7!#=m%!%Gh,7~O!$n0-7}O2Q7!$;r$80!s5%18Q8!$aJC7~!{$-~O1Q7!#=f&81!{$%81!{$'81!v6%8!w\2S82O1S83!sT$2!x['8!$<F&83!s{+Q82!x[J0!#B`/7Q18f6O1!x=$84!vN+f6!v0+f6!v/0!sV%!u|$!s/$!v7$!$=N%86!tx$!$=l$87!xLI!sn%Q1O!%9e%1S88O2S89f2Q88!xO28:!sH%;!xO&S8<!xR/!u,4!s{$!xZ%8:O6S8!tu$!%G$,8>!uT08;O2S8?Q8;!uO%@!s8&A!uO$@!uO%B!xf?8!#LD'O!t'%!u%%O2S8CO1S8D!sp$C!s8%E!sX$!$^q$S8FQ8C!xo3GO1S8H!sZ$G!xo+!$`K&8H!t++Q8G!xo?S8I!xr1f5O2S8J!#Ns%!$T9+!~W%!#Pk0!~E7!y/0!~@,8!%di+8K!~@O!$~l%8L!~7$8L!xf3M!sE%N!~7?!tb&!$~p&8!%E}$8O!x\-O!x\1NO2Q8N!sM%P!s5%18Q8P!~;C8O!xS-OO1Q!tn%O2S8Q!~;&Q!~;+Q!~;&Q!wY3RO1S8S!sT$!#MY'8!#MY&8S!s{+Q8R!#7pLQ!xC+!#_Q+!xC7!$~c/!xC7!$~^'8T!xB,T!xBLf0!~10U!xF%U!xF3V!sE%W!xFF!~+1!$=T$8X!xK-X!xK1WO2Q8W!sM%Y!s5%18Q8Y!xKDX!xK-XO1Q!ts%O2S8!$=u%8Z!xK+!$=l$Q8!$<128[O1S8\!sT$!#tB'8!#tB&8\!s{+Q8[!#7`M!xK2!#YA$Ff5!vG,!%ih$!$uj'!xj$O!s/+6S8]O2S8!#G$$8_!si$!y+-84Q!$~f'!#6Y0Q2\Q!#6<$`!w9-`!w9'!#62,aQ8;!w2&a!w2D`!w2-`!#6+/b!w2&b!w2+!%j^%8!$?[1S8cO1S8d!sT$c!w2+c!w2'd!#5{,c!w2W1!w2@Of5O1!$~m9!}1'!sJ$!{P%eO2f1Q8e!{o3fO6S8gO2S8!%'Y$8i!wb6!wV&:Q85!#7g$j!}Q,jO1S8kO2S8l!x/5f!$~u6!wz-m!wz,m!wzBf!$~u1!wx,n!wx&n!wx+!%IF%8n!ud3oO1S8p!sT$o!wx+!#Ij&8p!wx-o!wxdQ8h!zp-iO1S8qQ!$~u48f!wg%rO2S8sQ8rO6S8tO2S8u!wW%v!wW6!w24f0!vh'!$~uG8>!x6%!#tn,8w!vs+S8xO2S8!%&m%8!%&m'8!#Gn%8!%&m28zO1S8{!sT$!#rY'8!%&m&8{!vv-!#p_1S8!$\O0!vyH?Q8!%8J$S8}!vB%~!zs8f0Q8k!v&+!zU,!wd%!#Bl-w!zZ590!vA$91!za+91O1S92O2Q8|!x~U?Q8uQ!xT$93!u'$94!u'8!we$6f5O2!u3$S95!u6/f0Q!tP_h!x^-iO1S96!z>'97O2S98!th%9!th6!tV1!sw&9!z5%!t|$92O2S9!#Q['!$~-3!xr+!$~-K!u@>98!xo$f!$xf5!tz29:!{r=!v3%>Q!{V$9!%+V$9<!{]%9<O1S9=O2S9!w<$<!tg1S9?O1S9@!sQ$?!{Z'9!#v4&9@!uf,9?!#3Rb>Q8}!|k$_O1S9A!un;f0!umB9!w~+!#L7$!ug%B!uS1101S9CO1S9D!uS$C!uS+C!uS'D!uS-!#JY29E!uVW9!#P{$vO1S9F!xF<!v&&6!|$$!u3%!$]4&8<f0Q!tJ0!#3SC2!~Y$hO1S9H!#Vs284Q!t%-!tG&!#?z$!#3?&!#Vp&!#39,I!#32'1:Q9If!$zt-!v6K!$z=,98!#Gf4!tg8!#P6$1:Q8@!tB/S9J!{b8f0Q9=O2Q!xh8KO1S9L!xh$!$az'9!$az&9L!xh-K!{=W!$z=,!wA%M!uXB!u::!#RU1f0!#>O+9N!}x%1:Q9N!u~%!%m>%!{b%N!{b+Q9!$~h1S9PO1S9Q!uu$!$As'9!$As&9Q!uu-P!uu`8Q8^O1S9R!uu6!{M'!$vz'!v'D!#U5$1:Q8C!ug%S!ug'8F!s7%TQ9S!ub3UO1S9V!ub$U!ub+!$bB&9V!ub-U!sa3W!ueT!#AG-9H!#A?$!#@~%O2S9XO1S9Y!v'987!u:%Z!{^5!vA+!t`W!#;W,9M!#;O%O2S9[O1S9\!zV7!tP18B!tf%]!w[;f0O2Q!wA8!xj$_!wA$!#tJ'9!#tJ&9_!wA-^!y}Z7!#I|%f!uI$!$B[Cf!&%A+f!&%@%!$yi'!$zD$!s/'!wu$a!#Iw'9a!vS%bf!$ydK!so%Q1O!${E%1S9cO2f3Q9!#M>-000S9d!sE%e!#TV%S9f!#72/!u-6!s{$!#|+$9!%ow$9!&8v,9g!uR09eO2Q9!$fE$9h!s5%18Q9h!uJ%i!#|+B9!&8},!t%$!u#%O2S9j!#?,%j!s5%k!#4+&!#MQ$S9l!#|+&9j!#|+59mO1S9n!sh$m!y7+m!y7'n!t7+Q9m!y7N1!$-A+9b!uC&9fQ9i!u[69kQ9lQ9!%,p29oO1S9p!th$!#MZ'9!#MZ&9p!th-!#MZM!#|S$!$/d'9ZO!#<~&9ZQ9ZO3eQ89!{&5!$y]Cf8!y&%8!z#'q!yx3r!s>%s!yx+t!yx38!yx,!st,!$F7$9!#4l%!&9F,9!&9F%!$F7%9sO2Q9!&9m$9v!s5%18Q9v!y,%w!$x{B9!&9M,!t%$!u#%O2S9x!yx&!$7J$9y!yx'!$Di%9z!$/p&9x!$/p59{O1S9|!sh$!$8q'9{!x6'|!t7+Q9{!x6?!yj+Q9tQ9w!y_7yQ9zQ9!$D~29}O1S9~!tO$}!tO+}!tO'~!tO-}!tO?!$x{'!$x]Gf9!x<,9!x<%9O1f7Q!$wx':!#WZ+Q:!#W[%7Q!$w`+:1!$w`':1!wA$:2!$PKB:!#Wc+!sz$!#C+&S:3!x3%:3O1S:4O2S:5!x6&:3!x6%:6f8O2S:7Q1:Q:3!s3%!#n_2:9O1S::!sq$!&8m%>Q:!$`S&::!t?'Q:9!x;Hf0Q:!uH7:5Q:6Q:3!tM3;O1S:<!tM$;!tM+;!tM'<!tM,;!x9@!$PH>!}>>!$wg%:!%'f,:=!}='!$wO+:>!$wO':>O!$P8&:?!#3r':?Q:?!$P8/:!$Fg,:=!$wO,:@!x#&!#qS$:A!z:5!vW/!$P70f:!uA,:!uA%:O1f8Q!$vj':B!tF-B!$vj,:!#ql%:Df9O2S:E!y+$C!s3%F!w]3GO1S:H!tv$!#q}':!#TB&:H!s|'Q:G!~3;!u:1:DQ:!&;T2:IO1S:J!t3$!&93':!&93&:J!t3,!%s_1!$O}4:6O1S:K!#BX2!$FI&:E!t,+E!$lR$:!#OW00!u-3:DO1S:L!sc$D!v^%M!sf$!%uw&:L!tm%S:NO2S:OQ:D!ts00!vw%!%o45!tz%!%tM31NQ:L!$FP&:EQ:N!tu3100Q:!%jZ6>Q:!%^h&:K!|@%S:RO2S:S!$FO6:Mf0!uw5:!%Ot,NQ:KQ:QO2S:T!z]5!$Ol3f;!zT,;!zT%;O1f9Q!$uw':!%,W,:U!$m+,:!&91$S:!&8c&1WQ:W!sG/X!$GA&:W!$GA30!#3}/XQ:!#IB00!$GA4:O!w^%Y!}q,YQ:Y!$GA+:E!s@,EQ:E!$GA=:7Q:R!$8N$:6f8Q:R!$64&:7O1S:ZQ6?!s@$!$GA&!s=%[Q6A!s=-!xq2[Q:Z!xr&!&IF&:[!#5\+7!uv:Q:TQ:SQ:!%dK00!$OZ3!#8}$\!|7<F!|7+F!|7&F!|7BCO1S:]!sc$!#~c$:^!sf$!#[:&:]!|7'_O2S:`!~f1!|7+a!|72:4!|/7]!|/+FQ:_!tm3!|/$a!|/9!%hv&:\!|/'bO2S:c!|/8^f0!uo5!t$+!|/%\Q!#<d$d!|/>:V!{<-V!{</e!{<+V!{<BeQ:V!{<D`!vc%f!zz,fQ:f!{<-F!s@,FQ:F!{<?8Q:b!{<&3f!s3$!{<'8O1S:g!{<$3!{<-!s=$h!{<$3!{<:hQ:g!x#&!%%a&:h!{<,8!{<<dQ:c!#>t0!{<,!$OVO:AQ!#AT%@!#3x%i!#Fd&:@!#Fd1000S:jO1S:k!un$!%SI':!$Y~&:k!#=f&Q:!$Y};!tM2:iQ:@!t43lO1S:m!t4$!$l$':!$l$&:m!t4,!$l#1!$uc[!#RU=!$uj%:n!#AC,n!#RT&!$u`+:o!$u`':o!{4%p!#RMB:n!#8N,n!$u`,:!$@l%:!%41$:r!wl'!$@r$S:s!#RL&:q!#RL1!v^$tO1S:u!sh$!$>[':!$>[&:u!$t8':!$>Z?!wz,5PQ:p!x-7rQ:sQ:!#Ok2:vO1S:w!tN$!%8=':!%8=&:w!tN,!&?t?f!$u`79!&I-$:x!#Pp&:y!#3r=!#KnE!t$%Q18!s?-!t#%z!xH%{!xh-{!#L/&!$uj/:!$?v$:|O2Q:!$?3$:}Q!s5$18Q:}!x4%~!#LEC{!x~-{O1!s~&O2S;!%r@$Q;0O1S;!s8$!#eV&;!&ad%;!#L9$;4Q1:Q;!~l$S;!%QP2;6O1S;7!sq$!%yG';!#A]&;7!t@+Q;6!y1Hf0Q:~!uJ6;2Q;3Q;!#t;1S;8O1S;9!tN$!%Tb';!#5S&;9!tN-!%Tb?!#LHZQ9!$u;$;!#JP+Q;:O!#V`-!xB%4Q9!%wf$;;O2Q;!#nO$;<Q;!#nO%;<O!#L_&;=!#9<';=Q;=!#L_/;!%:A'O!t7%9!%_\&;>!xA&>!s5%!%Td7!#L`U!{5,!s?,!u@%!%SP$;A!t`-AO1Q;!%RM&;B!y`&!#Lm$;D!y`$B!s3%!#p}1S;FO1S;G!u8$!#AU';!&^|&;G!s}+Q;F!#8YEf0Q;CQ;B!t43HO1S;I!t4$H!t4+H!t4'I!t4-!%R[1!#L|4;3O1S;J!#Ck:;D!t-+!%k&+!t,%S;KO2Q;D!u>A;CO1S;L!sr$!#Cz$;M!su$!#Cz&;L!sv+NO2S;OQ;C!u'5S;!#M45!u2%!#M46;!#M4';DQ;N!tv7;!#M48;!#D'&;J!#4o&;RO2S;!#M57;Mf0!t%10!t%/1!tZ$JQ;QO2S;!#M5a!{%,!s?,!tn%!&Bu$;!$dS,;VO1Q;U!{%'!$?$$S;!$=S'WQ;X!sH0Y!#E:&;X!$mk@;YQ;!%1Z1!#E:4;!#MP$;!#e7+;ZQ;Z!#E:+;D!s@,DQ;D!#E:=;4Q;!#MP%;3f8Q;!#MP';4O1S;[Q6?!s@$!#E:&!s=%\Q6A!s=-!y52\Q;[!y6&4!x^'\!#6e,4!{;;;TQ;SQ;3!#6w6!#MQ,!#:0$]!|d<!#Vb';EQ!|U%E!|UBBO1S;^!sc$B!wy%_!sf$!#Za&;^!|U+`O2S;a!#3=3!wY%b!|U2;!%%V5Q;^!|M+EQ;`!tn7!so2!|M+!#bb&;]!|M+cO2S;d!|M8_f0!t%10!t%/!|M%]Q!#=q$e!|M>;!#Ui,;W!{@0f!{@+W!{@BfQ;W!{@Da!ve%g!z~,gQ;g!{@-!#Uj+;EQ;!#Uj>;5Q;c!{@&0f8Q;c!{@+5O1S;h!{@$0!{@-!s=$i!{@$0!{@:iQ;h!x%&!&XF&;i!{@-5!{@<eQ;d!#@&3!#MUV;!$:\$?Q;!%',%;j!#MU&;>!#m;5;kO1S;l!uo$k!|#+!$x;&;l!#>\'Q;k!|4A!tN+;jQ;!${A1S;mO1S;n!t5$!#uD';!#uD&;n!t5-!#uD1!#MWJ:yQ1!#y-L!%=|$;!$gG,;!$gG%!#y-%:xO2Q:!%v=$;p!s5%18Q;!%On$;q!#M_B;!$gN,!t%$9!&jU&;r!#BD%r!s5%s!ww'!&fz$S;t!#M`&;r!#y-5;uO1S;v!sh$u!vh+!#sJ&;v!t7+Q;!&ej1!x,;:yQ;q!x97sQ;tQ;!$hP1S;wO1S;x!tO$w!tO+!$DV&;x!tO-w!tO?f!$v4I8<Q!$&^78E!$&W7;yO1S;z!tm$y!tm+!%7|&;z!$&W+;y!v>C8!$7G$!$v4?9[f!$uq'!s2&!$v4&9X!sA-!s2%6Q9AQ6?Q8!$q+&96Q7bQ8!$vC&1OQ99!$v/$!$BI$O6Q8qQ7c!sI->Q94Q9F!#4k$93f!s3$!$uA%8~Q9A!s@%8}f4Q9A!$tF&9!'+x%7e!t$$Q!$u<+8iQ97!s@%8hf4Q97!s@+vQ8r!s@&uf4Q8r!s@+_!st+8^!$u</8iQ8t!$tQ$!st$8t!$u7';Q8!$tk$f5f4Q8g!s?/]!s?-]!s?%<Q6?!%vt$!v7%1;O1S;{Q7b!s<,H!s<&|Q7c!s<,!#5r-7Q1<!'3]1!#Cm&;!&M{/<O!s'$!~O$!'4U&8Q;!#zW%!ss%!$tx@1<Q;!&%R$;~O2f1Q;!&lb2<!$b'$<1!#V$%!#4^-!tf0;{!$Tg$<!$^$$<!&%C,<!&%C%!u-&<1O!s'$!sM$3!s5%18Q<!&lcC<!&%<,!sz$<!&lc&<!&lc%<!&lc'<!&lc%<!&lc2<5O1S<!{W$<!&lc'<!#;C&<6!s{+Q<!&lcW9`!{<$}Q9R!wL28!&v%19X!zj%9Y!um>9[O1Q9\!uK%9[!uK%9!$]~1S<7O1S<8!uK$7!uK+!#lT&<8!$8W'Q<7!uKJ0!$tx'!#?w:2=!t\%6=Q2<f3!}V-1|!|z+1{!s@-@Q1:!&/]%<9Q1zO2g00VIf4f3Q1z!#@]&<9O1S<:Q6?!sR%O6Q14!s<&;g00Wa!s>,!|F2!'K8,<!&pC$!zn'@Q<!%{r/<;!'R+1<9!{`3<O1S<=!#FY&!{[%<<!{=-!sG$>Q1=f2!|n%<!so$=!{@%?!}H+<?!}H:0!}H,!#G/$JQ<=!{D$!t%$!#Ho$<AO2f0Q<A!wc1S<!'7w$<C!}P7!tv+<>Q<@!tn&f0O2S<DQ<B!tp%!&+=,<!&+=%!u?'CO2Q<C!sM%F!s5%18Q<F!}YD!&+6,!sz$!tt%O2S<G!}Y&G!}Y+G!w@&!#~#1S<HO1S<I!sT$!#WW'<!#WW&<I!s{+Q<H!}YW!y@/2YQ2Kf!'As2<JO1S<K!xj2J!vN-!sG$L!vQ/KO2Q<K!vQ%M!xj,M!xjNK!vU$!t%$N!xK%O!xj%O!tn3!'7T$<Q!xj8!tv'<LQ<Nf2Q<DQ<P!tg%R!u9-R!xa1QO2Q<Q!sM%S!s5%18Q<S!xaDR!xa-RO1Q!tk%O2S<T!xa&T!xa+!$of%<!&Oh2<UO1S<V!sT$!$I-'<!#}q&<V!s{+Q<U!xaMf3!#So%5!'[z$Y<S<WQ<9f2!{s$4Q1:Q<Wf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.

Lemma uw_core_headH : forall s t src e cp,
  HarnessFacts.uw_core (iset_head s t) src e cp = iset_head (HarnessFacts.uw_core s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwHWm ()) [] "#'aGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g001PS11g001nS12Q11Q!s4$3<S13!s1&ZS14f4O!s@&53S15Q!sa$5MS16!s1&mS17g006JS18Q!s<'7cS19Q18g00ZTS1:f5f4O2S1;O1S1<g009\S1=O2g00::S1>g00;US1?g00=0S1@Q1;g00>KS1Ag00?[S1Bg00@9S1CO1f0O2O2Q1=!s'+;n010!s#$2!uV%DO1S1Ef1O2Q1>Q!s~$@^S1FQ1Dg00B:S1G!uK%CMS1HQ!sV%IQ1=f3g00DgS1Jf2Q1EO!s'$6O2S1K!t:&8Q1KO!t#$!ub&EDS1LQ19g00EbS1MQ1Jf1!sD$1g00G3S1Nf1Q!s>$Q1Eg00GPS1O!tB&PO2O1S1QO2f1Q1Q!u>01S1R!sE%S!tJ$O1!uC%Q1F!s%$DQ!u<$Q1IQ1Pf3Q1Jf2f1O2S1TQ1R!u+%U!sJ'HQ1UO1!uX$!sO$Q1SO!s'$!sM$V!s5&8Q1V!uS,Q1Ng00HiS1W!s7'9Q1O!tQ$UQ1Mg00JBS1X!s:$!t+$!t~$O2S1YO1!st$Y!st%?Q1Y!v^&Y!uZ-101S1ZO1S1[!sT$ZO!wx'Z!vO$XQ1[!s{+Q1Z!sa1!s4?Q1:!u%'7Q!zW'!u5$8f5!u~$O2S1\!vo'@f5Q1AQ1BQ1CO1Q14f5!u>%]!z#/S1^f5!z%3_O1S1`!z%,!wa$_!w=-!sG$a!w@/`O!s'$!w@$b!ym,b!w@/L!t{$!yc/Q!y^/`!w:$!t%$c!y:%d!yY%d!tn3e!sE%f!yY8!tv+aQ1cf3Q1TQ1e!tg%g!u9-g!yP1fO!s'$!sM$h!s5&8Q1h!yP0Q!yK6g!xD'O!sz&e!yF'i!yF&i!yF+i!v7&i!yF3jO1S1k!sT$j!yF+j!t$'k!s{+Q1j!yFM!#4M$lO3i201zpB0120Q13!uw$8!#5Z%Q15!uE$!ym6f0!t|&!ye&Q1;Q!yR1!#4S5mO1S1n!yP2m!w=-!sG$o!w@/nO!s'$!w@$p!yP,p!yPNn!wD$!t%$q!y1%r!yP%r!#4'2s!sE%t!yP8!tv+oQ1q!yP&s!tg%u!u9-u!yP1tO!s'$!sM$v!s5&8Q1v!yPDu!yP-!sz$s!yP'w!yP&w!yP+w!v7&w!yP3xO1S1y!sT$x!yP+x!t$'y!s{+Q1x!#3pNlO3!yG-0Q1:Q1@f4!#3W14!t}%zO2S1{f3O2S1|!sT$!yk;!#4K%!yq&S1}!y^;~O1S20!y^2~!wK-!sG$!wN/20O!s'$6O2S2!z^'8Q22!y^M20!wR$!t%$3!y?$24!y^$24!tn225!sE%6!y^8!tv'21Q23!y^%25!tg%7!u9,27!y^026O!s'$!sM$8!s5%18Q28!y^C27!y^,!sz$!tk%O2S29!y^%29!y^'29!v7%29!y^22:O1S2;!sT$:!y^'2:!t$&2;!s{+Q2:!y^Ri211i!yc$1!yc-?Q1{!xs%2<!yP$2=!yPD!#4@'!yE32>O1S2?!yE12>!w2-!sG$@!w5/?O!s'$!w5$A!yE,A!yEN?!w9$!t%$B!x~%C!yE%C!tn3D!sE%E!yE7!tv+2@Q2B!yE&D!tg%F!u9-F!yE1EO!s'$!sM$G!s5%18Q2G!yEDF!yE-FO1Q!tk%O2S2H!yE&H!yE+H!yE&H!yE3IO1S2J!sT$I!yE+I!yE'J!s{+Q2I!#3}V!y@/>Q2<!y@&Kf3O2!y=Af0!y56LO1S2M!y52L!vz-!sG$N!v}/MO!s'$!v}$O!y5,O!y5NM!w%$!t%$!#G9$2!#G9$2Q!tn3!#G9$2!#G97!tv+2NQ2P!y5&!#G0$2T!u9-T!y51SO!s'$!sM$U!s5%18Q2U!y5DT!y5-TO1Q2!#F~&2V!y5&V!y5+V!y5&V!y53WO1S2X!sT$W!y5+W!y5'X!s{+Q2W!y5Z9!#@R'!y0$Y!u>$6!y/;f!ya'1?Q1@f6!#:f16O1!#N=0S2Zf5O2S2[Q1:f6!s2%\!w}3]O1S2^f2!ym0]!wZ-!sG$_Q1=f4Q1Jf3Q2^O2Q2^!w]%`!ym,`!ym:2!ym,2!ym'^!wa$!t%$a!yN%bO2f2Q2b!tn01S2!#Gl$2d!ym8!tv'2_Q2a!tn&f2O2S2eQ2c!tp%f!uB-f!yv%!u?'dO2Q2d!sM%g!s5%18Q2g!yvDf!yv-fO1Q!tt%O2S2h!yv&h!yv+h!yv&h!yv3iO1S2j!sT$i!yv+i!yv'j!s{+Q2i!yvO:!yP82Zf6!xi3kO1S2l!xi2k!vM-!sG$m!vP/lO2Q2l!vP%n!xi,n!xiNl!vT$!t%$o!xJ%p!xi%p!tn3!#G,$2r!xi8!tv'2mQ2of4Q2eQ2q!tg%s!u9-s!x`1rO2Q2r!sM%t!s5%18Q2t!x`Ds!x`-sO1Q!tk%O2S2u!x`&u!x`+u!x`&u!x`3vO1S2w!sT$v!x`+v!x`'w!s{+Q2v!x`Mf5O2O3f!#Fc$2Q1HQ1^O1S2x!s4$!#3Q32[O1S2y!|4%z!xg-[!vT%f0!vN/yO2S2{Q2y!vQ%|!xa,|!xaNy!vU$!tG$}!xB%~!xa%~!xa230!sE$31!xa8!tp,2}!x`%3!#GQ$32!x`,32!x`031O2Q31!sM%!s5&18Q33!x`C32!x`,!sz$!tj%O2S34!x`%34!x`'34!v6%34!x`235O1S36!sT$5!x`'35!t$&36!s{+Q35!~B]2ZO1S37!xA$38!xA-Z!{o-!sJ$9!v8/7O2Q37!v8%:!#9$$3;!ty$:O1S3<!xMK37!xM$!t/$!w|$S3>O2S3?f2Q3>!xP3@!sH%!#F+$O1S3B!xS1!u&'39Q3=!xT&@O6S3CO2S3D!xW-D!xW1AO2S3EQ3A!uH%F!s8&G!uH$F!x$%H!x`@D!x`-DO1Q!tz%O2S3IO1S3J!sp$I!s8%K!sX$I!vU&LQ3!#DQ1S3MO1S3N!sZ$M!xi+M!xi'N!t++Q3M!x[?S3O!~N5S3PO3i221apB0122!#X`&O!~Z%3Q!s4$!~Z-!~H7Q!x}'!~?,3R!~?+3R!~?Of!}o&S!~6$3S!xd3T!sE%U!~6?Q39f0!x`&T!t]%V!x]-V!x]1UO2Q3U!sM%W!s5%18Q3W!~6DV!xT-VO1Q!tj%O2S3X!~6&X!~6+X!~6&X!wZ3YO1S3Z!sT$Y!xK+Y!xK'Z!s{+Q3Y!~6N3P!#WX/!#Y6$!x?$[!x?317f0!~O%\!xH>1Jf3f0O2S3]f!#6%%^!xP,^!xPLf0Q!~9'_!xP%_!xP3`!sE%a!xPB!~3,!#e>$3b!xQ-b!xQ1aO2Q3a!sM%c!s5%18Q3c!xQDb!xQ-bO1Q!tk%O2S3d!xQ&d!xQ+!#E/$Q3d!xQ3eO1S3f!sT$e!xQ+e!xQ'f!s{+Q3e!xQ]!#II$FQ1^!#@]&x!#Lo,3[O!s'$6S3gO2S3hf4O2S3i!s^$!x{-!#8C%}Q18f0!u_%j!sA'!#6]1[Q!#6G$!#Cm,3k!w='!#6=,lQ3A!w6&l!w6Dk!w6-k!#67/m!w6&m!w6+m!w6&m!w63nO1S3o!sT$n!w6+n!w6'o!#6-,n!w6J0!w6/1!w6<3Q!#dU%!#R[23[Q3Q!{=%pO2f1Q3!#Ey23qO6S3rO2S3s!wb%t!wb:?Q1:Q3:!#7c$u!}:,uO1S3vO2S3w!wx5f0!wl+f0!wk6x!wk,x!wkBf0!wj+!sq$!wi,y!wi&y!wi+y!wi&y!wi3zO1S3{!sT$z!wi+z!wi'{!wi-z!{yW!wi13!#I=,3tO1S3|!|%-!#4E$1Q3!#JC$3}O2S3~Q3}O6S40O2S4!#mQ$42!wW6!w24f0!vh'!|N%!{T?1:Q3D!x6$43!{^,43!vs+S4!tG$5!vv%4!#C~%?Q45!vv%4!#Cq1S46O1S47!sT$6!vv'46!t'&47!vv,46!sa38!vyU?Q3!#QJ$S49!vB%:!zs8f0Q3v!v&+!zU,!wd%!#Bh,!ur$!zZ24;!vA%<!za+4<O1S4!uw$!u'X41Q!xT$4>!u'%?!u'8!we$!tJ$!u3$S4@!u6/f0Q!tP^3!#Ok,!zP$4A!z>'4BO2S4C!th%D!th6!tV1!uI';!#E{$4E!u#$4!wZ$F!z;;!~a%!z`+}f0!#4<14GO1S4H!w3$G!~;$4I!ya$G!ya'H!ya-G!uk00!wYXC!y^$f4O2!uiB!uL=!vz'DQ!|E%J!yN%K!|L&KO1S4LO2S4Mf0Q4K!ui01S4NO1S4O!sQ$N!|I+N!uf'O!uf-N!#4Ab>Q49Q18Q3iO1S4P!un;f0!umB4M!v]'J!v]%!ug$Q!uS1!~;$RO1S4S!uS$R!uS+R!uS'S!uS-R!sa3T!uV<0!uV>>!t:$!{7$U!xF<!sR%3;!|o$!zw$!uf'f0Q!tG00!vwK3hQ4PO2g00[nS4VQ3hO1S4W!tM:f0!tD0!u3'E!|O$!|X%!uu2S4X!uxI3h!xP$!tM$YO2Q!tR<!sV':!#5z$4V!#S<$4Z!x>'[Q4!#JT1!sY$!y;,!#O>/0!#Zf&!tb-2Q1HQ3sO1S4\!#Zj238Q4[!ux3!#Cl$!#7@&!#Zg&!#7:,]!#73'1:Q4]f!#ue%!vQ8!u2=!uq-<O2Q4ZO2S4^Q!#Q^74_!uI&!#QY,4CO!$'<3!uF8!#Tj$1:Q3F!ty/S4`!|d619f0Q4LO2Q!|Y8aO1S4b!{E$a!|Y+a!|Y'b!|Y-a!u~?!v42!uU+!#No'O!wx&c!uXB!u::!#W11f0!#C/+4!#L&%1:Q4d!u~%!#K^%!#3S$d!#3S'Q4!#KX1S4fO1S4g!uu$f!uu+!#i<&4g!uu-f!uu_4Y!um6!|;-f0!yG&!}w1!v';!#Yi$1:Q3I!ug%!#jt%:Q3L!s7%iQ4!#jv24jO1S4k!ub$!$3N'4!$3N&4k!ub-!$3N1S4l!x\R8!#F#/4\!#Ew$!#E^%O2S4mO1S4n!v394^!u:%o!{^5f0!x8'!t`V!#@7,4c!#@/%O2S4pO1S4q!zV7!tP13H!tf%r!w[;!x4%!wA7!{a$t!wA$s!wA+!t[+t!wA-s!y}Z7Q3[f!uE$u!ta$!#v+/!#ux%!#5c$F!#5i&@f7!#v%17O!#v%24v!#FM,vO1S4wQ1=f5Q1Jf4!uF$!s;$xO2Q4x!xI%y!s=$!#ML$4V!s0&S4zf6O!#YK63!s:$1Q1Nf!#JU$JQ4xQ1O!t$&{!#Du$|O2f3Q4|!ux-000S4!#jU$4~!#YT%S5!#xZ-FQ1FQ!u8+4wQ4{!u0&f3O2S51Q4!zM%5!#jF,5!#jF%!uY&4~O2Q4~!sM%3!s5%18Q53!uL$54!uL/!#4`65!#jM,!t%$!u%%O2S5!#Lw%5!$BX$56!#4_%5!#L}$S57!t&%:Q55f6O2!yj258O1S59!sh$!$2e%>Q58!t<&59!t7+Q58!yjN!#:n&f0Q4z!uC&50Q54!u[656Q57Q5!#Nu25:O1S5;!th$!$35'5!$35&5;!th-!$35Mf6!#r,$g00L9S5<Q10Q4oO!#>=&4oQ4oO3eQ3?!{f5!z/0!u@%1f0f4!z-&1!#W1'@f8!{y28!{y45=O1!x<$=O1S5>!z5%?!zW25!#RP$5!#l='5B!zW35=!z3-!sr$CQ5>f6Q1J!$PL%5DQ5@!z8%E!sR-E!z_%!sO%Q5AO2Q5!#@W$5F!s5%18Q5!#lH$5Gf7!z_BE!z_-EO1Q5!#<G&5!$2Q%5H!s5%I!z_'!$2W$S5J!t&%:Q5Hf7!z_5KO1S5L!sh$K!xu+K!xu'L!t7+Q5K!zQHQ5BQ5G!zF7IQ5JQ5!$4625MO1S5N!tO$!#n$'5!#n$&5N!tO-!#n$?f7!#y?&!#4e-f!$>C$5O!xP+P!z75f!#4=3!z#+9!z#29!z#5Q!xc-QO1S5R!wk$!s1$Sf7Q1J!$-<%5Tf!$?%$5!$R],5!$R]%!sN%!u,&5!#D_$S5VO2S5WQ5V!s^%XQ5V!yO&X!x\%Yf8!yOBU!yO-UO1!#Ea&S5Z!yN&ZO1S5[O2S5\!yQ'Z!uQ&]f8O2S5^!yT$Z!s3%_!x-3`O1S5a!sq$`!x-+`!x-'a!t?'Q5`!#5%J5Y!yU7\Q5]Q5!$Ss1S5bO1S5c!tM$b!tM+!#ja&5c!tM,b!yT@8!yT&!#4a$!~c;!~['5Df4!wY%d!x9-d!~Q0!#4v%f4!x9%eO2S5fQ5!$Q~$5gQ5e!x9&gO1O2f7O2S5h!#6$'5hQ5hO3e!x8-d!x8-dO1!t#%O2S5!$Q\%5i!s5%j!{H5!vh/!{T&?!uU'!{Q':!{Q2:!{Q5!#k=,5kO1S5l!t[$!s1$mf8Q1Jf7f!uU$nf!$G,$5o!u'-oO!#8n$!tt$!$P6$S5qf9O2S5r!yz$p!s3%!#B=1S5tO1S5u!u[$t!xS+t!xS'u!s|'Q5t!#4D:!uw15qQ5p!t33vO1S5w!t3$!$-^'5!$-^&5w!t3,!$-]1f9!$-A,1Q1WQ5]O1S5x!#F'21Nf0!t,$r!t,+r!t,%f0!t+%S5yO2Q5r!u<A5qO1S5z!sq$q!vl%{!st$q!t{'z!su'|O2S5}Q5q!u%5S5~!#HM4!u0$60!u05Q5zf0!u'+5|!tu7!sw2!|U'5]!te'x!#5-%61O2S62!#4j$!#WE05{f0!t$10!t$/1!tY$xQ60O2S63!{P5!#7r/!{G1;!{G2;!{G464!{G,64O1S65Q1O!s1&6f9Q1Jf8!}`$67f!$,R$68!{G,68O!#9}$!uU$!$Nf$S6!#B1&1WQ6:!sG/;f:O2Q1:Q6:f:!#=/2!#5f-6;Q6!#Bb1f:!#4^25}!xC$6<!#3I'6<Q6<O3e!sJ&5r!#3c+rQ5rO3ei231bn0112301!t#%pB2123!w}$^Q61O2g00]FS6=Q5]f8Q61O3O6!y@$^O1S6>g00^]S6?!sE$O2O6!z_$!sB$@g00`7S6A!sB-!yj16@Q6>!yk&^!vE&6@!#7Y+^!{n;63Q62Q5]!#7k6e!}>-ZO1S6B!}><!#OL'5sQ!}0%s!}0BpO1S6C!sc$p!x4%D!sf$p!u4'C!}0&6EO2S6F!#3m3!wk%G!}025!$%X4NQ6C!}$+sQ6E!tm7!so2!}$+!$hv&6B!}$'HO2S6I!}$76Df0!t$10!t$/!}$$6BQ5[O2S6J!}$>69!{P-9!{P/K!{P+9!{PBKQ69!{PC6F!vc%L!{P,LQ6L!{P-s!{P,sQ5sO3e!{K<_Q6HO2Q6=Q5Zf8Q6H!{F+_O1S6MQ6?!#A1%!{A&!s=$NQ6A!s=-!w~2NQ6M!x#&_!wO'N!{<,_!{<<JQ6I!#@q3!{<&!u89!#=y8Q5jQ!#CQ%!$h~$S6O!#I|'i!#I|56PO1S6QQ18Q6P!{{'6P!u3'Q!#?R&Q6P!|/A!tM+6OQ5!$jB26RO1S6S!t4$!#m$'6!#m$&6S!t4,!#m#1!#IR$!uyE5PQ1!#VVA51f3!#7_$!$T$,6T!#VL/5OO2S6UQ5O!sP%V!s8$!u,$V!{7%W!#VOB6!$T2,6TO1!#KN$O2S6!$6e%6!#I7$6Y!wo&6!$6k$S6Z!#VN&6X!#VN56[O1S6\!sh$[!va+[!va'\!t6'Q6[!s`1!w};5PQ6W!u@66YQ6ZQ6!$8I26]O1S6^!tN$]!tN+!#=w&6^!tN,]!tN?!#U}$e!#\Q14|!#4Z$_!#Nk&6`!#3u=!#Hl+!#N@&5RQ5Sf7Q5!wC%J!}}$QO1Q5S!su%!$6L$6!$6s,6b!#N=6Q6!$TE$6cO2Q6!$SP$6dQ!s5$18Q6d!x&%e!#N;B6!$71,!t8$!s~%O2S6f!xu&fO1S6gO2S6h!xx'!$uj$S6if8O2S6!~%$6f!s3%k!wV3lO1S6m!sq$l!wV+l!wV'm!t@+Q6l!y#Hf0Q6e!x~7hQ6iQ6!#j~1S6nO1S6o!tN$!$4f'6!$4f&6o!tN-!$4f?!#N>SQ5!$fw$6p!x;-p!#N?6Q5?!x;%qO2Q6!$S'$6rQ!s5$18Q6rO!#N=&6!#9-+6sQ6s!#N=/6p!x:-pO1!s}&O2S6t!x:&t!s5%!#fY5!#N>=!#Mk'5lQ5mf8Q5n!z|-kO1Q5m!u6%v!u1%w!tV-wO1Q6v!tV'x!yO&y!#;f$z!yO$x!s3%{!x#3|O1S6}!u-$|!x#+|!x#'}!s}+Q6|!#8AEf0Q6yQ6!$tO1S6~O1S70!t4$~!t4+~!t4&70!t4-~!y#2!#Mk36iO1S71!#CS:6!$7:'6!$7:%f!t,'S72O2Q6z!u>A6yO1S73!sr$!#j+$74!su$y!t}'3!sv+5O2S76Q6y!u'5S77!#Mm4!u2%8!#Ck573!#Ck&6zQ75!tv7!sw2!#BM'!$^k&7!#3^&S7!tN$:!#Cl674f0!t%10!t%/1!tZ$1Q78O2S7;!{$5!#Mn4!#MC'65Q66f9Q67!zw,64O1Q6!#G1$7<!zw$7=!zw,7=O1Q7<!zw&7>!zw%7?!sH'WQ7?!sH0@!#Dp&7?!#Dp@7@Q7?!w\2!#Dp376!wp%A!~N+7AQ7A!#Dp+6z!~h,zQ6z!#Dp=6jQ79!#Dp$6if8Q79!#Dp&6jO1S7BQ6?!s@$!#Dp&!s=%CQ6A!s=-!y'2CQ7B!y+&!#xI&7C!#6J,j!{1;7;Q7:Q6i!#6\6!#M/,6fO1S7D!|Z<{!|Z+{Q!|K%{!|KBxO1S7E!sc$x!wy%F!sf$!%$V&7E!|K+GO2S7H!#333!wY%I!|K26g!|C7E!|C+{Q7G!tn7!so2!|C+!#~t&7D!|C+JO2S7K!|C8Ff0!t%10!t%/!|C%DQ6gO2S7L!|C>7>!{@->!{@0M!{@+>!{@BMQ7>!{@DH!ve%N!{@,NQ7N!{@-{!{@,{Q6{!{@?kQ7J!{@&ff8Q7J!{@+kO1S7O!{@$f!{@-!s=$P!{@$f!{@:PQ7O!x%&!$MN&7P!{@-k!{@<LQ7K!#?g3!#M3V6uQ!#BH%!%2b$S7Q!#M3&6t!#M357RO1S7SQ18Q7!#K}'7!#K}&7S!#>H'Q7R!|4A!tN+7QQ6!#c11S7TO1S7U!t5$T!t5+!#Jf&7U!t5-!$4[1!#M5J6`Q1!#M5CQ4|!#7U$!$\l,7V!#M6/6_O2Q6_!sM%W!s5%18Q7W!{8%X!#M3B7!$\s,!t%$!#Io$O2S7!%B?%7Y!s5%Z!wp&7!%BE$S7[!#M4&7Y!#M457\O1S7]!sh$\!va+\!va']!t7+Q7\!sa1!w~;6`Q7X!uB67ZQ7[Q7!%C|27^O1S7_!tO$^!tO+!#]q&7_!tO-^!tO?!#M6%!x@D3BQ!$-g73K!$-`77`O1S7a!tm$!#qb'7!#qb&7a!$-`+7!#qcC3Of5!ts>!$2B$p!#U%$Q6?!s2'6!sA'm!sA-!s2%6Q4PQ6?Q!$[/$O6Q4Ag00aQS7bQ!$V_$O6Q1OQ4DO1Q7bQ!$K7$O6Q3|g00bkS7c!sN-!$Lz$hQ4WO2S7dQ4Y!#4y$!s9$Q4Y!#4z$>Q7dQ4P!sA0P!sA'4?Q4U!sA%4>f4Q4U!s@+:!s[+49f4!sZ+?Q4D!zh$g00dFS7e!ts$Q1=!sE'3tQ4BO2Q7e!ty$Q4B!s_+2Q3}!s@%41f4Q3}!sZ+!%Db%7e!v9$!st+F!st$0!t;$e]S7f!sy&0!sE'1:Q1^f4O2S7gQ3rO2Q7f!s8$Q3r!sJ'7gQ3g!s@/g!#83&7gO1S7hQ6?!sl&!wD%!s=%iQ7b!s=-H!s=&jQ7c!s=-!#7#-7Q7h!%1507!%HZ&7j!$X%,7hO!s'$6O2S7k!#kc%8Q7k!zn%!ss%!%1,@7hQ7i!#=r$lO2f1Q7!#RZ-000S7!#Mi$7!$}[$O!$f-0!tf/7i!$^\$7m!t_%o!#5k,o!#5k$!u-'nO!s'$!sM$p!s5%18Q7!%FC/!#5d7!#uy,!sz$!tk%O2S7q!#5d%q!sj%?Q7q!xy&!#r-1S7rO1S7s!sT$!#sd'7!#sd%Q7s!s{+Q7r!~8?!#5^:4u!{]$9!|U%!wL/3}!vb14m!{-%4n!um>4pO1Q4q!uK%4!%Ii%4!#w827tO1S7u!uK$!#xE'7!#xE&7u!$=t'Q7t!uKM!z[$!#G3%2Q1H!%S?$!$~k7\O1S7vf2O2S7w!y:,2\!xt%f!$~k-7vO2S7xQ7!#TU$7y!zy,y!zy:2!zy,!$sR&7vQ1O!tG&z!zb%{O2f2Q7{!{%3!#^k$7}!{%7!tp-7z!$n0$7!#=m%!%Gh,7~O!$n0-7}O2Q7!$;r$80!s5%18Q8!$aJC7~!{$-~O1Q7!#=f&81!{$%81!{$'81!v6%8!w\2S82O1S83!sT$2!x['8!$<F&83!s{+Q82!x[J0!#B`/7Q18f6O1!x=$84!vN+f6!v0+f6!v/0!sV%!u|$!s/$!v7$!$=N%86!tx$!$=l$87!xLI!sn%Q1O!%9e%1S88O2S89f2Q88!xO28:!sH%;!xO&S8<!xR/!u,4!s{$!xZ%8:O6S8!tu$!%G$,8>!uT08;O2S8?Q8;!uO%@!s8&A!uO$@!uO%B!xf?8!#LD'O!t'%!u%%O2S8CO1S8D!sp$C!s8%E!sX$!$^q$S8FQ8C!xo3GO1S8H!sZ$G!xo+!$`K&8H!t++Q8G!xo?S8I!xr1f5O2S8J!#Ns%!$T9+!~W%!#Pk0!~E7!y/0!~@,8!%di+8K!~@O!$~l%8L!~7$8L!xf3M!sE%N!~7?!tb&!$~p&8!%E}$8O!x\-O!x\1NO2Q8N!sM%P!s5%18Q8P!~;C8O!xS-OO1Q!tn%O2S8Q!~;&Q!~;+Q!~;&Q!wY3RO1S8S!sT$!#MY'8!#MY&8S!s{+Q8R!#7pLQ!xC+!#_Q+!xC7!$~c/!xC7!$~^'8T!xB,T!xBLf0!~10U!xF%U!xF3V!sE%W!xFF!~+1!$=T$8X!xK-X!xK1WO2Q8W!sM%Y!s5%18Q8Y!xKDX!xK-XO1Q!ts%O2S8!$=u%8Z!xK+!$=l$Q8!$<128[O1S8\!sT$!#tB'8!#tB&8\!s{+Q8[!#7`M!xK2!#YA$Ff5!vG,!%ih$!$uj'!xj$O!s/+6S8]O2S8!#G$$8_!si$!y+-84Q!$~f'!#6Y0Q2\Q!#6<$`!w9-`!w9'!#62,aQ8;!w2&a!w2D`!w2-`!#6+/b!w2&b!w2+!%j^%8!$?[1S8cO1S8d!sT$c!w2+c!w2'd!#5{,c!w2W1!w2@Of5O1!$~m9!}1'!sJ$!{P%eO2f1Q8e!{o3fO6S8gO2S8!%'Y$8i!wb6!wV&:Q85!#7g$j!}Q,jO1S8kO2S8l!x/5f!$~u6!wz-m!wz,m!wzBf!$~u1!wx,n!wx&n!wx+!%IF%8n!ud3oO1S8p!sT$o!wx+!#Ij&8p!wx-o!wxdQ8h!zp-iO1S8qQ!$~u48f!wg%rO2S8sQ8rO6S8tO2S8u!wW%v!wW6!w24f0!vh'!$~uG8>!x6%!#tn,8w!vs+S8xO2S8!%&m%8!%&m'8!#Gn%8!%&m28zO1S8{!sT$!#rY'8!%&m&8{!vv-!#p_1S8!$\O0!vyH?Q8!%8J$S8}!vB%~!zs8f0Q8k!v&+!zU,!wd%!#Bl-w!zZ590!vA$91!za+91O1S92O2Q8|!x~U?Q8uQ!xT$93!u'$94!u'8!we$6f5O2!u3$S95!u6/f0Q!tP_h!x^-iO1S96!z>'97O2S98!th%9!th6!tV1!sw&9!z5%!t|$92O2S9!#Q['!$~-3!xr+!$~-K!u@>98!xo$f!$xf5!tz29:!{r=!v3%>Q!{V$9!%+V$9<!{]%9<O1S9=O2S9!w<$<!tg1S9?O1S9@!sQ$?!{Z'9!#v4&9@!uf,9?!#3Rb>Q8}!|k$_O1S9A!un;f0!umB9!w~+!#L7$!ug%B!uS1101S9CO1S9D!uS$C!uS+C!uS'D!uS-!#JY29E!uVW9!#P{$vO1S9F!xF<!v&&6!|$$!u3%!$]4&8<f0Q!tJ0!#3SC2!~Y$hO1S9H!#Vs284Q!t%-!tG&!#?z$!#3?&!#Vp&!#39,I!#32'1:Q9If!$zt-!v6K!$z=,98!#Gf4!tg8!#P6$1:Q8@!tB/S9J!{b8f0Q9=O2Q!xh8KO1S9L!xh$!$az'9!$az&9L!xh-K!{=W!$z=,!wA%M!uXB!u::!#RU1f0!#>O+9N!}x%1:Q9N!u~%!%m>%!{b%N!{b+Q9!$~h1S9PO1S9Q!uu$!$As'9!$As&9Q!uu-P!uu`8Q8^O1S9R!uu6!{M'!$vz'!v'D!#U5$1:Q8C!ug%S!ug'8F!s7%TQ9S!ub3UO1S9V!ub$U!ub+!$bB&9V!ub-U!sa3W!ueT!#AG-9H!#A?$!#@~%O2S9XO1S9Y!v'987!u:%Z!{^5!vA+!t`W!#;W,9M!#;O%O2S9[O1S9\!zV7!tP18B!tf%]!w[;f0O2Q!wA8!xj$_!wA$!#tJ'9!#tJ&9_!wA-^!y}Z7!#I|%f!uI$!$B[Cf!&%A+f!&%@%!$yi'!$zD$!s/'!wu$a!#Iw'9a!vS%bf!$ydK!so%Q1O!${E%1S9cO2f3Q9!#M>-000S9d!sE%e!#TV%S9f!#72/!u-6!s{$!#|+$9!%ow$9!&8v,9g!uR09eO2Q9!$fE$9h!s5%18Q9h!uJ%i!#|+B9!&8},!t%$!u#%O2S9j!#?,%j!s5%k!#4+&!#MQ$S9l!#|+&9j!#|+59mO1S9n!sh$m!y7+m!y7'n!t7+Q9m!y7N1!$-A+9b!uC&9fQ9i!u[69kQ9lQ9!%,p29oO1S9p!th$!#MZ'9!#MZ&9p!th-!#MZM!#|S$!$/d'9ZO!#<~&9ZQ9ZO3eQ89!{&5!$y]Cf8!y&%8!z#'q!yx3r!s>%s!yx+t!yx38!yx,!st,!$F7$9!#4l%!&9F,9!&9F%!$F7%9sO2Q9!&9m$9v!s5%18Q9v!y,%w!$x{B9!&9M,!t%$!u#%O2S9x!yx&!$7J$9y!yx'!$Di%9z!$/p&9x!$/p59{O1S9|!sh$!$8q'9{!x6'|!t7+Q9{!x6?!yj+Q9tQ9w!y_7yQ9zQ9!$D~29}O1S9~!tO$}!tO+}!tO'~!tO-}!tO?!$x{'!$x]Gf9!x<,9!x<%9O1f7Q!$wx':!#WZ+Q:!#W[%7Q!$w`+:1!$w`':1!wA$:2!$PKB:!#Wc+!sz$!#C+&S:3!x3%:3O1S:4O2S:5!x6&:3!x6%:6f8O2S:7Q1:Q:3!s3%!#n_2:9O1S::!sq$!&8m%>Q:!$`S&::!t?'Q:9!x;Hf0Q:!uH7:5Q:6Q:3!tM3;O1S:<!tM$;!tM+;!tM'<!tM,;!x9@!$PH>!}>>!$wg%:!%'f,:=!}='!$wO+:>!$wO':>O!$P8&:?!#3r':?Q:?!$P8/:!$Fg,:=!$wO,:@!x#&!#qS$:A!z:5!vW/!$P70f:!uA,:!uA%:O1f8Q!$vj':B!tF-B!$vj,:!#ql%:Df9O2S:E!y+$C!s3%F!w]3GO1S:H!tv$!#q}':!#TB&:H!s|'Q:G!~3;!u:1:DQ:!&;T2:IO1S:J!t3$!&93':!&93&:J!t3,!%s_1!$O}4:6O1S:K!#BX2!$FI&:E!t,+E!$lR$:!#OW00!u-3:DO1S:L!sc$D!v^%M!sf$!%uw&:L!tm%S:NO2S:OQ:D!ts00!vw%!%o45!tz%!%tM31NQ:L!$FP&:EQ:N!tu3100Q:!%jZ6>Q:!%^h&:K!|@%S:RO2S:S!$FO6:Mf0!uw5:!%Ot,NQ:KQ:QO2S:T!z]5!$Ol3f;!zT,;!zT%;O1f9Q!$uw':!%,W,:U!$m+,:!&91$S:!&8c&1WQ:W!sG/X!$GA&:W!$GA30!#3}/XQ:!#IB00!$GA4:O!w^%Y!}q,YQ:Y!$GA+:E!s@,EQ:E!$GA=:7Q:R!$8N$:6f8Q:R!$64&:7O1S:ZQ6?!s@$!$GA&!s=%[Q6A!s=-!xq2[Q:Z!xr&!&IF&:[!#5\+7!uv:Q:TQ:SQ:!%dK00!$OZ3!#8}$\!|7<F!|7+F!|7&F!|7BCO1S:]!sc$!#~c$:^!sf$!#[:&:]!|7'_O2S:`!~f1!|7+a!|72:4!|/7]!|/+FQ:_!tm3!|/$a!|/9!%hv&:\!|/'bO2S:c!|/8^f0!uo5!t$+!|/%\Q!#<d$d!|/>:V!{<-V!{</e!{<+V!{<BeQ:V!{<D`!vc%f!zz,fQ:f!{<-F!s@,FQ:F!{<?8Q:b!{<&3f!s3$!{<'8O1S:g!{<$3!{<-!s=$h!{<$3!{<:hQ:g!x#&!%%a&:h!{<,8!{<<dQ:c!#>t0!{<,!$OVO:AQ!#AT%@!#3x%i!#Fd&:@!#Fd1000S:jO1S:k!un$!%SI':!$Y~&:k!#=f&Q:!$Y};!tM2:iQ:@!t43lO1S:m!t4$!$l$':!$l$&:m!t4,!$l#1!$uc[!#RU=!$uj%:n!#AC,n!#RT&!$u`+:o!$u`':o!{4%p!#RMB:n!#8N,n!$u`,:!$@l%:!%41$:r!wl'!$@r$S:s!#RL&:q!#RL1!v^$tO1S:u!sh$!$>[':!$>[&:u!$t8':!$>Z?!wz,5PQ:p!x-7rQ:sQ:!#Ok2:vO1S:w!tN$!%8=':!%8=&:w!tN,!&?t?f!$u`79!&I-$:x!#Pp&:y!#3r=!#KnE!t$%Q18!s?-!t#%z!xH%{!xh-{!#L/&!$uj/:!$?v$:|O2Q:!$?3$:}Q!s5$18Q:}!x4%~!#LEC{!x~-{O1!s~&O2S;!%r@$Q;0O1S;!s8$!#eV&;!&ad%;!#L9$;4Q1:Q;!~l$S;!%QP2;6O1S;7!sq$!%yG';!#A]&;7!t@+Q;6!y1Hf0Q:~!uJ6;2Q;3Q;!#t;1S;8O1S;9!tN$!%Tb';!#5S&;9!tN-!%Tb?!#LHZQ9!$u;$;!#JP+Q;:O!#V`-!xB%4Q9!%wf$;;O2Q;!#nO$;<Q;!#nO%;<O!#L_&;=!#9<';=Q;=!#L_/;!%:A'O!t7%9!%_\&;>!xA&>!s5%!%Td7!#L`U!{5,!s?,!u@%!%SP$;A!t`-AO1Q;!%RM&;B!y`&!#Lm$;D!y`$B!s3%!#p}1S;FO1S;G!u8$!#AU';!&^|&;G!s}+Q;F!#8YEf0Q;CQ;B!t43HO1S;I!t4$H!t4+H!t4'I!t4-!%R[1!#L|4;3O1S;J!#Ck:;D!t-+!%k&+!t,%S;KO2Q;D!u>A;CO1S;L!sr$!#Cz$;M!su$!#Cz&;L!sv+NO2S;OQ;C!u'5S;!#M45!u2%!#M46;!#M4';DQ;N!tv7;!#M48;!#D'&;J!#4o&;RO2S;!#M57;Mf0!t%10!t%/1!tZ$JQ;QO2S;!#M5a!{%,!s?,!tn%!&Bu$;!$dS,;VO1Q;U!{%'!$?$$S;!$=S'WQ;X!sH0Y!#E:&;X!$mk@;YQ;!%1Z1!#E:4;!#MP$;!#e7+;ZQ;Z!#E:+;D!s@,DQ;D!#E:=;4Q;!#MP%;3f8Q;!#MP';4O1S;[Q6?!s@$!#E:&!s=%\Q6A!s=-!y52\Q;[!y6&4!x^'\!#6e,4!{;;;TQ;SQ;3!#6w6!#MQ,!#:0$]!|d<!#Vb';EQ!|U%E!|UBBO1S;^!sc$B!wy%_!sf$!#Za&;^!|U+`O2S;a!#3=3!wY%b!|U2;!%%V5Q;^!|M+EQ;`!tn7!so2!|M+!#bb&;]!|M+cO2S;d!|M8_f0!t%10!t%/!|M%]Q!#=q$e!|M>;!#Ui,;W!{@0f!{@+W!{@BfQ;W!{@Da!ve%g!z~,gQ;g!{@-!#Uj+;EQ;!#Uj>;5Q;c!{@&0f8Q;c!{@+5O1S;h!{@$0!{@-!s=$i!{@$0!{@:iQ;h!x%&!&XF&;i!{@-5!{@<eQ;d!#@&3!#MUV;!$:\$?Q;!%',%;j!#MU&;>!#m;5;kO1S;l!uo$k!|#+!$x;&;l!#>\'Q;k!|4A!tN+;jQ;!${A1S;mO1S;n!t5$!#uD';!#uD&;n!t5-!#uD1!#MWJ:yQ1!#y-L!%=|$;!$gG,;!$gG%!#y-%:xO2Q:!%v=$;p!s5%18Q;!%On$;q!#M_B;!$gN,!t%$9!&jU&;r!#BD%r!s5%s!ww'!&fz$S;t!#M`&;r!#y-5;uO1S;v!sh$u!vh+!#sJ&;v!t7+Q;!&ej1!x,;:yQ;q!x97sQ;tQ;!$hP1S;wO1S;x!tO$w!tO+!$DV&;x!tO-w!tO?f!$v4I8<Q!$&^78E!$&W7;yO1S;z!tm$y!tm+!%7|&;z!$&W+;y!v>C8!$7G$!$v4?9[f!$uq'!s2&!$v4&9X!sA-!s2%6Q9AQ6?Q8!$q+&96Q7bQ8!$vC&1OQ99!$v/$!$BI$O6Q8qQ7c!sI->Q94Q9F!#4k$93f!s3$!$uA%8~Q9A!s@%8}f4Q9A!$tF&9!'+x%7e!t$$Q!$u<+8iQ97!s@%8hf4Q97!s@+vQ8r!s@&uf4Q8r!s@+_!st+8^!$u</8iQ8t!$tQ$!st$8t!$u7';Q8!$tk$f5f4Q8g!s?/]!s?-]!s?%<Q6?!%vt$!v7%1;O1S;{Q7b!s<,H!s<&|Q7c!s<,!#5r-7Q1<!'3]1!#Cm&;!&M{/<O!s'$!~O$!'4U&8Q;!#zW%!ss%!$tx@1<Q;!&%R$;~O2f1Q;!&lb2<!$b'$<1!#V$%!#4^-!tf0;{!$Tg$<!$^$$<!&%C,<!&%C%!u-&<1O!s'$!sM$3!s5%18Q<!&lcC<!&%<,!sz$<!&lc&<!&lc%<!&lc'<!&lc%<!&lc2<5O1S<!{W$<!&lc'<!#;C&<6!s{+Q<!&lcW9`!{<$}Q9R!wL28!&v%19X!zj%9Y!um>9[O1Q9\!uK%9[!uK%9!$]~1S<7O1S<8!uK$7!uK+!#lT&<8!$8W'Q<7!uKJ0!$tx'!#?w:2=!t\%6=Q2<f3!}V-1|!|z+1{!s@-@Q1:!&/]%<9Q1zO2g00g5f4f3Q1z!#@]&<9O1S<:Q6?!sR%O6Q14!s<&;g00hL!s>,!|F2!'K8,<!&pC$!zn'@Q<!%{r/<;!'R+1<9!{`3<O1S<=!#FY&!{[%<<!{=-!sG$>Q1=f2!|n%<!so$=!{@%?!}H+<?!}H:0!}H,!#G/$JQ<=!{D$!t%$!#Ho$<AO2f0Q<A!wc1S<!'7w$<C!}P7!tv+<>Q<@!tn&f0O2S<DQ<B!tp%!&+=,<!&+=%!u?'CO2Q<C!sM%F!s5%18Q<F!}YD!&+6,!sz$!tt%O2S<G!}Y&G!}Y+G!w@&!#~#1S<HO1S<I!sT$!#WW'<!#WW&<I!s{+Q<H!}YW!y@/2YQ2Kf!'As2<JO1S<K!xj2J!vN-!sG$L!vQ/KO2Q<K!vQ%M!xj,M!xjNK!vU$!t%$N!xK%O!xj%O!tn3!'7T$<Q!xj8!tv'<LQ<Nf2Q<DQ<P!tg%R!u9-R!xa1QO2Q<Q!sM%S!s5%18Q<S!xaDR!xa-RO1Q!tk%O2S<T!xa&T!xa+!$of%<!&Oh2<UO1S<V!sT$!$I-'<!#}q&<V!s{+Q<U!xaMf3!#So%5!'[z$Y<S<WQ<9f2!{s$4Q1:Q<Wf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.

Lemma uw_fresh_lenH : forall s b g t,
  HarnessFacts.uw_fresh (iset_length s t) b g = iset_length (HarnessFacts.uw_fresh s b g) t.
Proof. reflexivity. Qed.

Lemma uw_fresh_headH : forall s b g t,
  HarnessFacts.uw_fresh (iset_head s t) b g = iset_head (HarnessFacts.uw_fresh s b g) t.
Proof. reflexivity. Qed.

(** the leave's state and record at a head *)
Lemma sR_headH : forall s r h, Infl6B.sR (iset_head s h) r = iset_head (Infl6B.sR s r) h.
Proof. reflexivity. Qed.

Lemma sL_headH : forall s c r h, Infl6C.sL (iset_head s h) c r = iset_head (Infl6C.sL s c r) h.
Proof.
  intros s c r h. unfold Infl6C.sL.
  change (Infl6B.noupd (iset_head s h) r) with (Infl6B.noupd s r).
  change (Infl6C.ckA (iset_head s h) c r) with (Infl6C.ckA s c r).
  destruct (Infl6B.noupd s r); reflexivity.
Qed.

Lemma head_lenH : forall s h l, iset_head (iset_length s l) h = iset_length (iset_head s h) l. Proof. reflexivity. Qed.

Lemma cL_headH : forall v s c r h, Infl6C.cL v (iset_head s h) c r = Infl6C.cL v s c r.
Proof.
  intros v s c r h. unfold Infl6C.cL.
  change (Infl6B.noupd (iset_head s h) r) with (Infl6B.noupd s r).
  change (Infl6C.ckA (iset_head s h) c r) with (Infl6C.ckA s c r).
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
