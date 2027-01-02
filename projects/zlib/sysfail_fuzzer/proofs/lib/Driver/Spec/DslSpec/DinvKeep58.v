(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzCloseM GzRunNoWf GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepGz DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma gzclose_lift_J : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall (d1 : DS) g, dinv d1 -> OKG d1 -> GzCloseRunS.gzclose_ok g -> d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31 ->
    dT (fun d => d = d1) (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g))
       (fun _ d => MJ GZCLOSE_TICKS_S d1 d).
Proof.
  intros RUN d1 g Hd Ho Hok Hr.
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d1 Hd) as Hpc.
  destruct (RUN g Hok (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & _).
  cbv beta in Erun. rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  assert (Hn' : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= GZCLOSE_TICKS_S) by (unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *; lia).
  unfold GZCLOSE_TICKS_S in Hn', Hr.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite gz_ntick_rev; lia)) as [F ND]. rewrite gz_ntick_rev in F.
  assert (Hids : logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (dinv_zapply_ids d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W' L A' H00 HBY HID]; destruct W'; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d1; reflexivity]|].
  unfold GZCLOSE_TICKS_S in *. destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma hget_gz_J : JAt 0 (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
  (fun w => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g).
Proof.
  intros d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (choice_J _ d0 Hd Ho)|]. intros start.
  apply dT_pure. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| exact M1]. intros slot' e g E Eg. inversion E; subst. exact (O1 _ g Eg).
  - split; [| exact M1]. intros slot' e g E. discriminate.
Qed.



Lemma gzc_call_J : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall v (d1 : DS) g, dinv d1 -> OKG d1 -> GzCloseRunS.gzclose_ok g -> d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31 ->
    dT (fun d => d = d1) (GzCloseArmS.gzc_call raw_malloc raw_free v g) (fun _ d => True /\ MJ GZCLOSE_TICKS_S d1 d).
Proof.
  intros RUN v d1 g Hd Ho Hok Hr.
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  assert (L : dT (fun d => d = d1) (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g))
                (fun _ d => True /\ MJ GZCLOSE_TICKS_S d1 d)).
  { eapply dT_conseq; [exact (gzclose_lift_J RUN d1 g Hd Ho Hok Hr)| intros d E; exact E| intros a d M; split; [exact I| exact M]]. }
  unfold GzCloseArmS.gzc_call.
  destruct (v =? 0)%N; [exact L|].
  unfold GzCloseM.gzclose_m in L.
  destruct (v =? 1)%N.
  - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MR].
    + first [exact L | (rewrite MR in L; exact L)].
    + apply dT_ret. intros d ->. split; [exact I| exact (MJ_mono 0 _ d1 d1 (MJ_refl d1 Hd Ho) HG0)].
  - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [MW|MW].
    + first [exact L | (rewrite MW in L; exact L)].
    + apply dT_ret. intros d ->. split; [exact I| exact (MJ_mono 0 _ d1 d1 (MJ_refl d1 Hd Ho) HG0)].
Qed.

 
Theorem ad_step58 : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros RUN d s (Hd & Hr & Hp).
  assert (H : dT (fun x => x = d) (GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps) (fun _ x => dinv x)).
  { pose proof (W_start d Hd (proj1 (proj2 Hp)) Hr) as W0.
    unfold GzCloseArmS.op_gz_close.
     
    eapply (stepW _ _ 0 _ d d _ _ W0 ltac:(lia) hget_gz_J). intros w d2 Vw W2.
    eapply (stepW _ _ 0 _ d d2 _ _ W2 ltac:(lia) (choice_J 3)). intros v d3 _ W3.
    destruct w as [[slot e]|]; [| exact (retW _ _ d d3 W3)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (retW _ _ d d3 W3).
     
    cbv zeta.
    pose proof W3 as ((D3 & O3 & F3) & (_ & Han & _) & Hk3).
    assert (R3 : d_alloc_n d3 + GZCLOSE_TICKS_S < 2^31) by (destruct F3; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia).
    eapply (stepW_at _ _ GZCLOSE_TICKS_S _ d d3 (fun _ => True) _ W3 ltac:(unfold GZCLOSE_TICKS_S; lia)
              (gzc_call_J RUN v d3 g D3 O3 (Vw slot e g eq_refl Ep) R3)).
    intros r d4 _ W4.
    pose proof W4 as ((D4 & O4 & F4) & R4 & Hk4).
     
    destruct (GzCloseArmS.gzc_closes v (h_n e)).
    - try unfold DslPrimD.modify. apply dT_modify_bind. cbv beta. unfold DslZlibS.forget_slot.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) h_empty)).
      assert (W5 : W (0 + 0 + GZCLOSE_TICKS_S) d d5).
      { split; [| split; [exact R4| exact Hk4]].
        split; [exact (dinv_clear_slot d4 slot D4)|].
        split; [apply OKG_set; [exact O4| cbn; intros g' E; discriminate E]|].
        apply mf_set_h; [exact F4| exact Hk4]. }
      pose proof W5 as ((D5 & O5 & _) & _ & _).
      eapply (stepW_at _ _ 0 _ d d5 (fun t => t = d_t d5) _ W5 ltac:(lia) (tget_J d5 D5 O5)). intros t d6 _ W6.
      unfold DslZlibDS.znote.
      eapply (noteW _ _ _ d d6 _ W6 ltac:(unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia)). intros d7 W7.
      exact (retW _ _ d d7 W7).
    - try unfold DslPrimD.ret.
      eapply dT_bind with (R := fun _ x => x = d4); [apply dT_ret; intros x ->; reflexivity|]. intros [].
      eapply (stepW_at _ _ 0 _ d d4 (fun t => t = d_t d4) _ W4 ltac:(lia) (tget_J d4 D4 O4)). intros t d6 _ W6.
      unfold DslZlibDS.znote.
      eapply (noteW _ _ _ d d6 _ W6 ltac:(unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia)). intros d7 W7.
      exact (retW _ _ d d7 W7). }
  exact (H d s eq_refl).
Qed.
