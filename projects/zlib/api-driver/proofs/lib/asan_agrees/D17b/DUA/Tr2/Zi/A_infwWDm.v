(* g-residue (inflate() G6 case D, the model side,           ): the hooked call's denied result (A_infwWm.kfWA at None)
   against the machine's MEM return, the model half of U's ZiInflDU.infl_D_core:
   - the denied result is the MEM return over the hooked leave's lv_pre (lv_so is None: leave_need, no window);
   - its state is a SEQ twin's of the machine's MEM state over the twin's unpadded leave (U's lv_pre_leave, SEQ_INFL16D,
     brel up to a dead length), and its return record the machine's (cL at the twin's leave). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts InflateInvApi InflateHmBridge InflateIeq InflateIeqApi InflateIeq16D InflateCarDef InflateInvCall InflateCarInflate InflateResFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.   (* zlib 1.4: the requested pair (w_deny_rqp*A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateHmBridge.

Lemma w_deny_modelA : forall (v : InflCtx6.icv) ist sT zc flush s0 c0 r0 wh wp hd1 t garb,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT ->
  HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  InflateArms.inf_loop ivar_16 flush (InflateInvApi.W1M sT (icall_of_zcall zc))
    = (InflateArms.SLeave, mkW s0 c0 r0) ->
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  let X := A_infwWm.kfWA flush wh hd1 t garb None in
  fst (fst X) = iset_mode (fst (HB.lv_pre wh)) MEM
  /\ snd (fst X) = zret_of_icall (snd (HB.lv_pre wh)) Z_MEM_ERROR /\ snd X = hd1
  /\ InflateIeq.SEQ (fst (fst X)) (iset_mode (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) MEM)
  /\ snd (fst X) = zret_of_icall (Infl6C.cL v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) Z_MEM_ERROR.
Proof.
  intros v ist sT zc flush s0 c0 r0 wh wp hd1 t garb CARi ZC N4 SQ G ELp SRL NN WN ELt HI HO. cbv zeta.
  (* the hooked leave asks and is denied: lv_so is None *)
  assert (NH : HB.lv_need flush wh = true).
  { destruct SRL as [-> | (l & -> & _ & _)]; [| rewrite HB.lv_need_len]; rewrite (HB.lv_need_eq flush wp G); exact NN. }
  assert (SN : HB.lv_so flush wh None = None).
  { unfold HB.lv_so. rewrite NH.
    destruct (is_window_blk (fst (HB.lv_pre wh))) eqn:EW; [| reflexivity].
    exfalso. destruct (HB.lv_pre_fields wh) as (_ & _ & Ewb & _). rewrite Ewb in EW.
    assert (X : is_window_blk (w_s (RESTORE wh)) = is_window_blk (w_s (RESTORE wp))).
    { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl, RESTORE. destruct wp; reflexivity. }
    rewrite X, WN in EW. discriminate EW. }
  unfold A_infwWm.kfWA. rewrite SN. cbn [HB.lv_fin fst snd].
  (* the twin's leave, against the hooked one *)
  destruct (ZiInflDU.lv_pre_leave v s0 c0 r0 HI HO) as (LS & LZ).
  assert (ELt' : InflateArms.inf_loop ivar_16 flush (HB.went sT zc) = (InflateArms.SLeave, mkW s0 c0 r0))
    by (rewrite HB.went_W1M; exact ELt).
  destruct (InflateIeq16D.SEQ_INFL16D ist sT zc flush wp (mkW s0 c0 r0) CARi ZC N4 SQ ELp ELt') as ((ZEQ & SQR) & EDT).
  assert (BR : HB.brel (iset_mode (fst (HB.lv_pre wh)) MEM, zret_of_icall (snd (HB.lv_pre wh)) Z_MEM_ERROR)
                       (iset_mode (fst (HB.lv_pre wp)) MEM, zret_of_icall (snd (HB.lv_pre wp)) Z_MEM_ERROR)).
  { destruct SRL as [-> | (l & -> & _ & Ll)]; [apply HB.brel_refl|].
    rewrite HB.lv_pre_len. cbn [fst snd]. rewrite InflateCarInflate.mode_length.
    apply HB.brel_len. right. split; [apply ZiInflDU.live_length_mem0 | exact Ll]. }
  assert (ESN : snd (HB.lv_pre wh) = snd (HB.lv_pre wp)).
  { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. rewrite HB.lv_pre_len. reflexivity. }
  pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => ltac:(discriminate X)) SQR) as SQJ. cbn [fst] in SQJ.
  rewrite LS in SQJ.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact SQJ|].
  rewrite ESN, <- LZ. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT).
Qed.

(** the denied result's own facts, independent of which answer the hooks give at the call's d: its carrier (car_inflate
    on the run the hooks deny, at a hooks' state whose schedule bit 0 is set), its result ranges (infl_res_facts_car
    at a grant: the same z_stream and output, U's ERM / leave_same), its blocks and window (ibw) and its head *)
Lemma w_deny_factsA : forall (req garb : Z -> Z -> Z) ist zc flush hd wh wp hd1 (rq : Z),
  InflateCarDef.CAR ist -> is_head ist = 0 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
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
  /\ ZiInflHmU.ibw (iset_mode (fst (HB.lv_pre wh)) MEM) = ZiInflHmU.ibw ist
  /\ is_head (iset_mode (fst (HB.lv_pre wh)) MEM) = is_head ist.
Proof.
  intros req garb ist zc flush hd wh wp hd1 rq CARi H0 ZC N4 Hc G ELp SRL NN WN EALL.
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
      pose proof (InflateResFacts.infl_res_facts_car a ist zc flush CARi H0 ZC N4) as RF.
      rewrite ERM in RF. rewrite ESN.
      unfold InflateResFacts.res_facts in *. unfold zret_of_icall in *. cbn [zr_strm zr_rc zr_consumed zr_output] in *.
      destruct RF as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      split; [unfold Z_MEM_ERROR; lia|]. split; [exact A6|]. split; [exact A7 | exact A8].
    + split; cycle 1.
      { (* the head: 0, kept by the loop (ZiInflDU.loop_head0), the leave and the MEM mode *)
        assert (ELH : forall w, is_head (fst (HB.lv_pre w)) = is_head (w_s w)).
        { intros [s c r]. unfold HB.lv_pre, RESTORE. cbv zeta. cbn [w_s w_c w_r].
          destruct (_ && _); cbn [fst]; destruct s; reflexivity. }
        assert (EMH : forall X, is_head (iset_mode X MEM) = is_head X) by (intros []; reflexivity).
        rewrite EMH, ELH, H0.
        assert (EWH : is_head (w_s wh) = is_head (w_s wp)).
        { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl. cbn [w_s]. destruct (w_s wp); reflexivity. }
        rewrite EWH.
        exact (ZiInflDU.loop_head0 ivar_16 flush (HB.went ist zc) wp ltac:(rewrite ZiInflDU.went_head; exact H0)
                 ltac:(rewrite ELp; reflexivity)). }
      (* the blocks and the window: kept by the loop (inf_loop_ibw), the leave and the MEM mode *)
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

(** zlib 1.4 (                 ): the requested pair (ZiSeqR.rqp) of the two denied states, for srep_infA's twin
    relation ZiSeqR.SEQr. NEW lemmas beside w_deny_modelA / w_deny_factsA, whose statements stand as they were
    (DUA/Zc/ZcInfWJFA cites them): the machine's MEM state and the model's are a mode store over the leave's first
    part (lv_pre) of a loop exit, and the loop, went, lv_pre and the dead length keep the pair (ZiKeepRq). *)
Lemma w_deny_rqpA : forall (v : InflCtx6.icv) sT zc flush s0 c0 r0,
  InflateArms.inf_loop ivar_16 flush (InflateInvApi.W1M sT (icall_of_zcall zc))
    = (InflateArms.SLeave, mkW s0 c0 r0) ->
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  ZiSeqR.rqp (iset_mode (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) MEM) = ZiSeqR.rqp sT.
Proof.
  intros v sT zc flush s0 c0 r0 ELt HI HO.
  destruct (ZiInflDU.lv_pre_leave v s0 c0 r0 HI HO) as (LS & _).
  assert (ELt' : InflateArms.inf_loop ivar_16 flush (HB.went sT zc) = (InflateArms.SLeave, mkW s0 c0 r0))
    by (rewrite HB.went_W1M; exact ELt).
  rewrite ZiKeepRq.rqp_set_mode, <- LS, ZiKeepRq.lv_pre_rqp.
  exact (ZiKeepRq.went_loop_rqp ivar_16 flush sT zc _ _ ELt').
Qed.

Lemma w_deny_rqpmA : forall ist zc flush wh wp,
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  ZiSeqR.rqp (iset_mode (fst (HB.lv_pre wh)) MEM) = ZiSeqR.rqp ist.
Proof.
  intros ist zc flush wh wp ELp SRL.
  rewrite ZiKeepRq.rqp_set_mode, ZiKeepRq.lv_pre_rqp.
  assert (EWH : ZiSeqR.rqp (w_s wh) = ZiSeqR.rqp (w_s wp)).
  { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl. cbn [w_s].
    first [apply ZiKeepRq.rqp_set_length | destruct (w_s wp); reflexivity]. }
  rewrite EWH. exact (ZiKeepRq.went_loop_rqp ivar_16 flush ist zc _ _ ELp).
Qed.
