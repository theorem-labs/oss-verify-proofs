(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader
  InflateCarDef InflateCarReq InflateCarrier InflateCarrier14 InflateInvCall InflateCarInflate InflateW0Frame InflateTabsCall
  InflateCarTabs InflateInv InflateResFacts InflateHmBridge HarnessFacts.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ ZtKeepU ZtKeepI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gz_init2_car : GzReadCarS.gz_init2_car_stmt.
Proof.
  intros St hooks z g st zr g' E. unfold GzReadCarS.car4.
  split; [exact (InflateCarrier.car_init2 InflateState.ivar_16 St hooks _ 31 g st zr g' eq_refl E)|].
  split; [exact (ZtKeepQ.iinit2_carq InflateState.ivar_16 St hooks _ 31 g st zr g' E)|].
  split; [exact (ZtKeepQ.iinit2_carw InflateState.ivar_16 St hooks _ 31 g st zr g' E)|].
  exact (ZtKeepU.iinit2_head InflateState.ivar_16 St hooks _ 31 g st zr g' E).
Qed.

 
Lemma gz_resetH_car : GzReadCarS.gz_resetH_car_stmt.
Proof.
  intros St hooks st z g st' z' rc g' C4 E. unfold GzReadCarS.car4 in *. destruct C4 as (C & Q & W & H).
  split; [exact (InflateCarrier14.car_resetH St hooks st z g st' z' rc g' E C Q W)|].
  split; [exact (ZtKeepQ.iresetH_m_carq St hooks st z g st' z' rc g' E Q)|].
  split; [exact (InflateCarrier14.carw_resetH St hooks st z g st' z' rc g' E W)|].
  destruct (ZtKeepQ.iresetH_m_head St hooks st z g st' z' rc g' E) as [E1|E1]; rewrite E1; [exact H| reflexivity].
Qed.



Lemma gz_inflate_hm_car_zc : GzReadCarS.gz_inflate_hm_car_zc_stmt.
Proof.
  intros St hooks st inp left z g st' zr hd' g' C4 LEN ZC E. unfold GzReadCarS.car4 in *. destruct C4 as (C & Q & W & H).
  assert (N4 : ZIface.zlength (ZIface.zc_input (ZIface.mkZCall inp left z)) + 4 < 2 ^ 32).
  { change (Z.of_nat (length inp) + 4 < 2 ^ 32). lia. }
  split; [exact (InflateCarInflate.car_inflate InflateState.ivar_16 _ _ _ _ _ _ _ _ eq_refl ZC N4 E C)|].
  split; [exact (ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ E Q)|].
  split.
  { exact (ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ E
             (InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _ E eq_refl C (proj1 (proj2 (proj2 W))))
             (proj2 (InflateCarTabs.cart_tabs _)
                (@InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _ _ E
                   (proj1 (InflateCarTabs.cart_tabs _) (proj2 (proj2 (proj2 W))))))
             W). }
  rewrite (ZtKeepI.ihm_head _ _ _ _ _ _ _ _ _ _ _ _ E). exact H.
Qed.



Lemma car_wbytes : forall s, InflateCarDef.CAR s -> GzReadCarS.wbytes s.
Proof.
  intros s C. destruct C as (((SR & _) & _) & _). unfold GzReadCarS.wbytes. unfold InflateInv.SRNGq in SR.
  repeat (let W := fresh "W" in destruct SR as [W SR]; try exact W).
Qed.



Lemma hm_res : forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
  (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header) (g' : St),
  GzReadCarS.car4 st -> Z.of_nat (length inp) <= 65536 -> InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
  InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
    GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
  InflateResFacts.res_facts (ZIface.zlength inp) left zr.
Proof.
  intros St hooks st inp left z g st' zr hd' g' C4 LEN ZC E. destruct C4 as (C & _ & _ & H0).
  set (zc := ZIface.mkZCall inp left z) in *.
  assert (N4 : ZIface.zlength (ZIface.zc_input zc) + 4 < 2 ^ 32).
  { change (Z.of_nat (length inp) + 4 < 2 ^ 32). lia. }
  change (InflateResFacts.res_facts (ZIface.zlength (ZIface.zc_input zc)) (ZIface.zc_avail_out zc) zr).
  destruct (Inflate.inflateStateCheck st) eqn:Hc.
  - pose proof (InflateResFacts.infl_res_facts_car None st zc ZIface.Z_NO_FLUSH C H0 ZC N4) as RF.
    unfold HarnessFacts.inflate_p in RF. rewrite Hc in RF. cbn [fst snd] in RF.
    unfold InflateHead.inflate_hm in E. rewrite Hc in E. unfold ZIface.sret in E. injection E as _ EZ _ _.
    rewrite <- EZ. exact RF.
  - pose proof (proj1 (InflateCarrier.CAR_UIc st) C) as (U & WC & _).
    destruct (InflateHmBridge.inflate_hm_bridge InflateState.ivar_16 hooks st zc ZIface.Z_NO_FLUSH
                GzHeader.gz_header_zero g _ g' U ZC N4 WC E) as [a [B | (wh & wp & ELp & SRL & DN)]].
    + destruct B as (_ & _ & _ & B4). cbn [fst snd] in B4. rewrite B4.
      exact (InflateResFacts.infl_res_facts_car a st zc ZIface.Z_NO_FLUSH C H0 ZC N4).
    + destruct DN as (_ & EX & _). cbn [fst] in EX. injection EX as _ EZ. rewrite EZ.
      pose proof (InflateHmBridge.rg_exit InflateState.ivar_16 ZIface.Z_NO_FLUSH st zc U ZC N4 WC) as G.
      rewrite ELp in G. cbn [snd] in G.
      set (a1 := Some (Z.to_N 0, fun _ : Z => 0)).
      assert (NN' : InflateHmBridge.lv_so ZIface.Z_NO_FLUSH wp a1 <> None).
      { unfold InflateHmBridge.lv_so. destruct (InflateHmBridge.lv_need ZIface.Z_NO_FLUSH wp); [| discriminate].
        destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wp))); discriminate. }
      pose proof (InflateResFacts.infl_res_facts_car a1 st zc ZIface.Z_NO_FLUSH C H0 ZC N4) as RF.
      rewrite (InflateHmBridge.inflate_p_went InflateState.ivar_16 _ st zc ZIface.Z_NO_FLUSH Hc), ELp in RF.
      cbv beta iota in RF.
      rewrite <- (InflateHmBridge.leave_same ZIface.Z_NO_FLUSH wp _ G NN') in RF.
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp))
        by (destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity | rewrite InflateHmBridge.lv_pre_len; reflexivity]).
      rewrite ESN.
      destruct (InflateHmBridge.lv_so ZIface.Z_NO_FLUSH wp a1) as [s'|]; [| exfalso; exact (NN' eq_refl)].
      cbn [InflateHmBridge.lv_fin snd] in RF.
      unfold InflateResFacts.res_facts, InflateState.zret_of_icall in RF |- *.
      cbn [ZIface.zr_strm ZIface.zr_rc ZIface.zr_consumed ZIface.zr_output] in RF |- *.
      destruct RF as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      split; [unfold ZIface.Z_MEM_ERROR; lia|]. split; [exact A6|]. split; [exact A7 | exact A8].
Qed.

 
Lemma gz_init2_wb : GzReadCarS.gz_init2_wb_stmt.
Proof.
  intros St hooks z g st zr g' E. pose proof (gz_init2_car St hooks z g st zr g' E) as C4.
  split; [exact C4| exact (car_wbytes st (proj1 C4))].
Qed.

 
Lemma gz_resetH_wb : GzReadCarS.gz_resetH_wb_stmt.
Proof.
  intros St hooks st z g st' z' rc g' (C4 & _) E. pose proof (gz_resetH_car St hooks st z g st' z' rc g' C4 E) as C4'.
  split; [exact C4'| exact (car_wbytes st' (proj1 C4'))].
Qed.

 
Lemma gz_inflate_hm_olen : GzReadCarS.gz_inflate_hm_olen_stmt.
Proof.
  intros St hooks st inp left z g st' zr hd' g' C4 LEN ZC E.
  destruct (hm_res St hooks st inp left z g st' zr hd' g' C4 LEN ZC E) as (_ & _ & _ & _ & _ & _ & (_ & O) & _).
  exact O.
Qed.

 
Lemma gz_inflate_hm_zrng : GzReadCarS.gz_inflate_hm_zrng_stmt.
Proof.
  intros St hooks st inp left z g st' zr hd' g' C4 LEN ZC E.
  destruct (hm_res St hooks st inp left z g st' zr hd' g' C4 LEN ZC E) as (A1 & A2 & A3 & A4 & _).
  exact (conj A1 (conj A2 (conj A3 A4))).
Qed.

 
Lemma gz_inflate_hm_wb_zc : GzReadCarS.gz_inflate_hm_wb_zc_stmt.
Proof.
  intros St hooks st inp left z g st' zr hd' g' (C4 & _) LEN ZC E.
  pose proof (gz_inflate_hm_car_zc St hooks st inp left z g st' zr hd' g' C4 LEN ZC E) as C4'.
  destruct (hm_res St hooks st inp left z g st' zr hd' g' C4 LEN ZC E) as (_ & _ & _ & _ & _ & _ & _ & OB).
  split; [exact OB| split; [exact C4'| exact (car_wbytes st' (proj1 C4'))]].
Qed.
