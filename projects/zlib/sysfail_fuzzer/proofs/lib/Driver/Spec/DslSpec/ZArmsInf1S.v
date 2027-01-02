(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsBridgeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
 
 
 
Section P.
  Theorem arm17_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 17%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_getdict.
    apply (armG_specP X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw.
    asteps_k.
  Qed.

  Theorem arm19_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 19%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_prime.
    apply (armG_specP X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
    lazymatch goal with E : inflatePrime_m _ _ _ = (?st', ?rc) |- armGH _ _ _ _ (bindD (hstore _ _ (ZO_inf ?z _) _) _) _ =>
      destruct (ikp_facts _ z _ _ (iprime_ikp _ _ _ _ _ E) (CARq_rqk _ _ (iprime_rq _ _ _ _ _ E)) HOI) as [HB HO] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HO| cbv; split; discriminate| exact Hn64|].
    asteps_k.
  Qed.

  Theorem arm21_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 21%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
     
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_query_r2.
    apply (armG_specP X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw.
    asteps_k.
  Qed.

  Theorem arm14_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 14%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_new. unfold note_msg.
    apply (armG_specP X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
     
    apply (armG_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitP.dsl_choice_mfv _ _ _ _ _ (AMZ GZ)); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    asteps_k. apply armG_zalloc; intros ok. asteps_k.
     
    intros d1 M1.
    lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_new _ _ X 0 1 d0 d1 req_fa G0 RIf (RIs wb));
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateInit2_runN| |] end.
    -  
      intros [os zr] d2 HRf M2. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M2) end.
      asteps_k.
    -  
      intros [os zr] d2 es HRs M2. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 1) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?wb + WB_BIAS] => assert (Hn64 : 0 <= wb + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else iwb_of ?b ?m) + _ < _ =>
          pose proof (iwb_of_range b m ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stGv.
      { eapply (hput_fileX GZ X (za_ids es) (0 + 1 + 1) d0 d3 _ _ _ M3);
          [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold inf_blks; cbn [length];
            match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end
          | reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End P.


 
 
 
Section L.
  Theorem arm17_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 17%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_getdict.
    apply (armQ_specL X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw.
    lsteps_k.
  Qed.

  Theorem arm19_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 19%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_prime.
    apply (armQ_specL X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
    lazymatch goal with E : inflatePrime_m _ _ _ = (?st', ?rc) |- armQH _ _ _ _ (bindD (hstore _ _ (ZO_inf ?z _) _) _) _ =>
      destruct (ikp_facts _ z _ _ (iprime_ikp _ _ _ _ _ E) (CARq_rqk _ _ (iprime_rq _ _ _ _ _ E)) HOI) as [HB HO] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HO| cbv; split; discriminate| exact Hn64|].
    lsteps_k.
  Qed.

  Theorem arm21_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 21%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
     
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_query_r2.
    apply (armQ_specL X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw.
    lsteps_k.
  Qed.

  Theorem arm14_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 14%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_new. unfold note_msg.
    apply (armQ_specL X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
     
    apply (armQ_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ _ (AMZ GZ)); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    lsteps_k. apply armQ_zalloc; intros ok. lsteps_k.
     
    intros d1 M1.
    lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_newL _ _ X 0 1 d0 d1 req_fa G0 RIf (RIs wb));
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateInit2_runN| |] end.
    -  
      intros [os zr] d2 HRf M2. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M2) end.
      lsteps_k.
    -  
      intros [os zr] d2 es HRs M2. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 1) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?wb + WB_BIAS] => assert (Hn64 : 0 <= wb + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else iwb_of ?b ?m) + _ < _ =>
          pose proof (iwb_of_range b m ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stQv.
      { eapply (hput_fileXL GZ X (za_ids es) (0 + 1 + 1) d0 d3 _ _ _ M3);
          [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold inf_blks; cbn [length];
            match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end
          | reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End L.

 
 
 
Theorem armLS_14 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 14%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm14_L GZ)]. Qed.

Theorem armPS_14 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 14%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm14_P GZ)]. Qed.

Theorem armLS_17 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 17%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm17_L GZ)]. Qed.

Theorem armPS_17 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 17%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm17_P GZ)]. Qed.

Theorem armLS_19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 19%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm19_L GZ)]. Qed.

Theorem armPS_19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 19%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm19_P GZ)]. Qed.

Theorem armLS_21 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 21%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm21_L GZ)]. Qed.

Theorem armPS_21 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 21%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm21_P GZ)]. Qed.
