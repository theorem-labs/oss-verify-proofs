(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
     InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsBridgeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf3S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation HKfa := (hooksD req_fa G0).

 
 
 
 
Lemma req_fa_u32_I : forall x c, 0 <= c <= 4 -> 0 <= req_fa (wrap32 x) c <= REQMAXD.
Proof. intros x c Hc. pose proof (wrap32_range x). unfold req_fa, REQMAXD. nia. Qed.

 
 
 
Definition CIf (a : option inflate_state * Z) : Prop := fst a = None.
Definition CIs (z : zstrm) (t : Z) (a : option inflate_state * Z) (es : list zev) : Prop :=
  exists dd, fst a = Some dd /\ snd a = Z_OK /\ inf_blks dd = za_ids es /\ OI_D (ZO_inf z dd).

Section Copy.
  Variables (z : zstrm) (st : inflate_state).
  Hypothesis HOI : OI_D (ZO_inf z st).

  Theorem inflateCopy_runN : run_lemmaN 2 req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) CIf (CIs z).
  Proof.
    

    pose proof (OI_D_inf z st HOI) as Hc. pose proof HOI as HOI2. cbn [OI_D] in HOI2. destruct HOI2 as (Hm & Hw & Hrq).
    pose proof req_fa_istate as RS. pose proof (req_fa_window (is_wbits st) Hw) as RW.
    intros t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
    unfold Api14.inflateCopy14_m. rewrite Hc. cbv beta iota.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
    {  
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
      - exists 1%nat. split; [reflexivity| lia].
      - unfold gev. rewrite F0. repeat constructor.
      - unfold gev. rewrite F0. cbn; lia.
      - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
    destruct (is_window_blk st) as [w0|] eqn:Hwb; cbv beta iota.
    -  
      rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
      pose (ISSUE := [gev t sc cf 0 (req_fa 1 SIZEOF_inflate_state); gev t sc cf 1 (req_fa (shl32 1 (is_wbits st)) 1)]).
      unfold ggr at 1. destruct (gden t sc cf 1) eqn:F1; cbv beta iota.
      +  
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [| reflexivity].
        constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity;
          [ exists 2%nat; split; [reflexivity| lia]
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota;
            repeat (apply Forall_cons; [cbn [req_okT]; first [exact I| assumption]|]); apply Forall_nil
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota; cbn [nZA]; lia
          | apply (balanced_lifo _ ISSUE);
            [ unfold allocs_only, ISSUE; repeat constructor; apply gev_alloc
            | unfold ISSUE, gev; rewrite ?F0, ?F1; reflexivity ] ].
      +  
        rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. unfold gev. rewrite F0, F1. cbv beta iota.
        split.
        { cbn [rev app chrono]. unfold gtk.
          repeat match goal with
                 | |- True => exact I
                 | |- _ = _ /\ _ => split; [reflexivity|]
                 | |- (1 <= _ <= _) /\ _ => split; [assumption|]
                 end. }
        split; [cbn [length]; lia|]. split; [reflexivity|].
        eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
    -  
      rewrite ZLogFacts.sret_run.
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. unfold gev. rewrite F0. cbv beta iota.
      split.
      { cbn [rev app chrono]. unfold gtk.
        repeat match goal with
               | |- True => exact I
               | |- _ = _ /\ _ => split; [reflexivity|]
               | |- (1 <= _ <= _) /\ _ => split; [assumption|]
               end. }
      split; [cbn [length]; lia|]. split; [reflexivity|].
      eexists. split; [reflexivity|]. split; [reflexivity|]. split; [unfold inf_blks; cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite Hwb; reflexivity|].
      cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
  Qed.
End Copy.


 
 
 
Lemma armG_zalloc_i5 : forall {B} (g : bool -> MDP B) X k (d0 : DS) n Q,
  (forall ok, armG X k d0 (g ok) Q) -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armG_step; [intros; apply dsl_zalloc_mfZ; assumption| exact Hg]. Qed.

Theorem arm23_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 23%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armG_specP X (23 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
  apply (armG_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| asteps_k].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armG_zalloc_i5; intros ok. cbv beta. asteps_k.
  intros d1 M1.
  eapply (zliftD_new _ _ X (0 + 2 + GZCLOSE_TICKS_S) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  -  
    intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2 + GZCLOSE_TICKS_S + 2) d0 m Q) by exact (G d M2) end.
    asteps_k.
  -  
    intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stG.
    { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 2 + GZCLOSE_TICKS_S + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stGv.
    { eapply (hput_fileX GZ X (za_ids es) (0 + 2 + GZCLOSE_TICKS_S + 2 + 1) d0 d3 _ _ _ M3);
        [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold inf_blks; cbn [length];
            match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end
          | reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

 
 
 
Lemma armQ_zalloc_i5 : forall {B} (g : bool -> MDP B) (X : list (bptr * Z)) k (d0 : DS) n Q,
  (forall ok, armQ X k d0 (g ok) Q) -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armQ_step; [intros; apply dsl_zalloc_mfLZ; assumption| exact Hg]. Qed.

Theorem arm23_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 23%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armQ_specL X (23 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
  apply (armQ_want_inf GZ); [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| lsteps_k].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armQ_zalloc_i5; intros ok. cbv beta. lsteps_k.
  intros d1 M1.
  eapply (zliftD_newL _ _ X (0 + 2 + GZCLOSE_TICKS_S) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  - intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2 + GZCLOSE_TICKS_S + 2) d0 m Q) by exact (G d M2) end.
    lsteps_k.
  - intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stQ.
    { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 2 + GZCLOSE_TICKS_S + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stQv.
    { eapply (hput_fileXL GZ X (za_ids es) (0 + 2 + GZCLOSE_TICKS_S + 2 + 1) d0 d3 _ _ _ M3);
        [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold inf_blks; cbn [length];
            match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end
          | reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

 


 
Definition BIf (a : option inflate_state * zstrm * Z) : Prop := fst (fst a) = None.
Definition BIs (t : Z) (a : option inflate_state * zstrm * Z) (es : list zev) : Prop :=
  exists st, fst (fst a) = Some st /\ snd a = Z_OK /\ [is_self_blk st] = za_ids es.

Theorem inflateBackInit_runN : forall z wb, run_lemmaN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false) BIf BIs.
Proof.
  intros z wb t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflateBackInit_m.
  pose proof req_fa_istate as RS.
  destruct (false || (wb <? 8) || (15 <? wb)) eqn:Hb; cbv beta iota.
  {  
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 0%nat. split; [reflexivity| lia].
    - constructor.
    - cbn; lia.
    - intros ps bs _. reflexivity. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  {  
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 1%nat. split; [reflexivity| lia].
    - unfold gev. rewrite F0. repeat constructor.
    - unfold gev. rewrite F0. cbn; lia.
    - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
   
  cbv zeta. rewrite ZLogFacts.sret_run.
  eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
  right. unfold gev. rewrite F0. cbv beta iota.
  split.
  { cbn [rev app chrono]. unfold gtk.
    repeat match goal with
           | |- True => exact I
           | |- _ = _ /\ _ => split; [reflexivity|]
           | |- (1 <= _ <= _) /\ _ => split; [assumption|]
           end. }
  split; [cbn [length]; lia|]. split; [reflexivity|].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

 
Theorem inflateBackEnd_runF : forall s z,
  run_lemmaF req_fa G0 (fun hk => inflateBackEnd_m hk s z) (fun _ F => F = [is_self_blk s]).
Proof.
  intros s z t sc cf. exists (z, Z_OK), (mkG t sc cf [ZF (is_self_blk s)]), [is_self_blk s].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

 
Lemma libinvX_of_frees : forall (d : DS) nb F rest ps,
  libinvXZ nb d -> Permutation nb (F ++ rest) ->
  libinvXZ rest (sd_blocks d (rapply (map ZF (rev F)) ps (d_blocks d))).
Proof.
  intros d nb F rest ps (P & O & S & B) HF.
  assert (PB : Permutation (map fst (d_blocks d)) (rev F ++ (rest ++ slots_blks (d_h d)))).
  { etransitivity; [exact P|]. rewrite app_assoc. apply Permutation_app_tail.
    etransitivity; [exact HF|]. apply Permutation_app_tail. apply Permutation_rev. }
  pose proof (rapply_frees_perm (rev F) ps (d_blocks d) _ PB) as PR.
  split; [| split; [destruct d; exact O| split; [destruct d; cbn [DState.d_blocks DState.sd_blocks]; apply incl_Forall with (l1 := d_blocks); [apply rapply_frees_incl; apply frees_onlyZ_map| exact S]|
    destruct d; cbn [DState.d_blocks DState.sd_blocks DState.d_h] in *; eapply Forall_impl; [| exact B]; intros e He; eapply Nat.le_trans; [apply nbigE_frees_le| exact He]]]].
  destruct d; cbn [DState.d_blocks DState.sd_blocks DState.d_h] in *. exact PR.
Qed.

Theorem zliftD_freeX : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X nb k (d0 d1 : DS)
                             (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPX nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPX rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_req_okP|].
  intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecP_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) ps d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest ps L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem zliftD_freeXL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) (X : list (bptr * Z)) nb k (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPXL nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPXL rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecL (atQ X d2) (g a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecL_bind; [apply (zliftD_frees_L X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_onlyZ_map|].
  intros a'. apply dspecL_pointwise. intros d s mo (-> & -> & HQ).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecL_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) [] d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest [] L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

 
Lemma ibr_self : forall {Ti To} (inf : Ti -> Ti * list Z) (outf : To -> list Z -> To * bool) s win in_null bytes ic oc in_n,
  is_self_blk (ibr_s (inflateBack_m inf outf s win in_null bytes ic oc in_n)) = is_self_blk s.
Proof. intros. reflexivity. Qed.

 
Theorem inflateBackInit_reqs : forall z wb, log_reqsN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false).
Proof.
  intros z wb t sc cf a g' E.
  destruct (inflateBackInit_runN z wb t sc cf) as (r & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; eapply chrono_req; exact CH|].    
  rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.
Theorem inflateBackEnd_reqs : forall s z, log_reqsN 0 req_fa G0 (fun hk => inflateBackEnd_m hk s z).
Proof.
  intros s z t sc cf a g' E.
  destruct (inflateBackEnd_runF s z t sc cf) as (a2 & g2 & F & E2 & _ & _ & _ & Hlog & _).
  rewrite E2 in E. injection E as <- <-. rewrite Hlog.
  split; [apply Forall_map, Forall_forall; intros; exact I|].    
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

Theorem arm24_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 24%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armG_specP X (24 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
  asteps_k.
  intros d1 M1.
  eapply (zliftD_new _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  -  
    intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M2) end.
    asteps_k.
  -  
    intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stGv; [apply (tget_X X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stG; [apply (tput_X X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeX _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPX_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M5) end.
      asteps_k.
Qed.

Theorem arm24_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 24%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armQ_specL X (24 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
  lsteps_k.
  intros d1 M1.
  eapply (zliftD_newL _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  - intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M2) end.
    lsteps_k.
  - intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stQv; [apply (tget_XL X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stQ; [apply (tput_XL X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeXL _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPXL_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M5) end.
      lsteps_k.
Qed.

 
 
 
Theorem armLS_23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 23%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm23_L GZ)]. Qed.

Theorem armPS_23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 23%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm23_P GZ)]. Qed.

Theorem armLS_24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 24%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm24_L GZ)]. Qed.

Theorem armPS_24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 24%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm24_P GZ)]. Qed.
