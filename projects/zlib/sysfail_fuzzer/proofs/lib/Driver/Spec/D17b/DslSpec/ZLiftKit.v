(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc RSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftZCFacts ZLiftZCFactsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma zapply_balanced : forall (l : list zev) ps t (d : DS),
  balanced l -> (nZA l <= length ps)%nat -> zapply (rev l) ps t d = sd_alloc_n d t.
Proof. intros l ps t d HB Hlen. unfold zapply. rewrite (HB ps (d_blocks d) Hlen). destruct d; reflexivity. Qed.

Lemma dinv_sd_alloc_n : forall (d : DS) t, dinv d -> 0 <= t < 2^31 -> d_alloc_n d <= t -> dinv (sd_alloc_n d t).
Proof.
  intros d t [W L A H00 HBY HID] Ht Hle. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  eapply ids_ok_mono; [exact HID| exact Hle].
Qed.

 
Lemma logT_tick : forall n g g', logT n g g' -> 0 <= zg_tick g -> zg_tick g + n < 2^32 ->
  zg_tick g <= zg_tick g' <= zg_tick g + n.
Proof.
  intros n g g' LT Hg Hn. destruct (lt_tick _ _ _ LT) as (k & E & Hk). rewrite E, ticks_eq; lia.
Qed.

 
 
 
Section KitP.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.                  
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.
  

  Hypothesis LZE : LI_ZT_ES_law libinv.
  #[local] Abbreviation MP := (ArmKitP.MP libinv).

  Theorem zliftD_mf : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                             (req garb : Z -> Z -> Z) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemma n req garb m ->
    (forall a d2, MP (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
    dspecP (atG X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlen; apply Nat.le_refl).
    eapply dspecP_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  Qed.

   
  Theorem zliftZC_mf : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                             (req garb : Z -> Z -> Z) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemma n req garb m ->
    (forall a d2, MP (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
    dspecP (atG X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecP_bind; [apply (ZLiftZCFactsP.zliftZC_G _ X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    assert (E1 : zapply (rev (zg_log g')) ps (zg_tick g') d1 = sd_alloc_n d1 (zg_tick g'))
      by (apply zapply_balanced; [exact (lt_bal _ _ _ LT)| rewrite Hlen; apply Nat.le_refl]).
    assert (MA : MP (k + n) d0 (sd_alloc_n d1 (zg_tick g'))).
    { split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
      split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
      destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia. }
    destruct (ZHooksS.has_deny (zg_log g')) eqn:HD.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_deny as ZD. unfold ZLiftZCFacts.zapplyZC_deny_stmt in ZD.
      rewrite (ZD _ _ _ _ HD), E1 in HG |- *.
      eapply dspecP_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      destruct MA as (DA & LA & FA). split; [| split].
      + destruct DA as [W L A0 H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + pose proof (LZE _ (zt_sys (d_t (sd_alloc_n d1 (zg_tick g')))) DslZlibS.ENOMEM LA) as LE.
        pose proof ZLiftZCFactsP.zt_set_sys_same as ZS. unfold ZLiftZCFacts.zt_set_sys_same_stmt in ZS. rewrite ZS in LE. exact LE.
      + destruct FA; constructor; cbn in *; try assumption; try lia.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_nodeny as ZN. unfold ZLiftZCFacts.zapplyZC_nodeny_stmt in ZN.
      rewrite (ZN _ _ _ _ HD), E1 in HG |- *.
      eapply dspecP_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      exact MA.
  Qed.    

   
  Theorem zliftD_mfv : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (R : A -> Prop) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemmaR n req garb m R ->
    (forall a d2, R a -> MP (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
    dspecP (atG X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb R Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT & HR).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlen; apply Nat.le_refl).
    eapply dspecP_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  Qed.

   
  Theorem zliftZC_mfv : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (R : A -> Prop) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemmaR n req garb m R ->
    (forall a d2, R a -> MP (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
    dspecP (atG X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb R Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT & HR).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecP_bind; [apply (ZLiftZCFactsP.zliftZC_G _ X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    assert (E1 : zapply (rev (zg_log g')) ps (zg_tick g') d1 = sd_alloc_n d1 (zg_tick g'))
      by (apply zapply_balanced; [exact (lt_bal _ _ _ LT)| rewrite Hlen; apply Nat.le_refl]).
    assert (MA : MP (k + n) d0 (sd_alloc_n d1 (zg_tick g'))).
    { split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
      split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
      destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia. }
    destruct (ZHooksS.has_deny (zg_log g')) eqn:HD.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_deny as ZD. unfold ZLiftZCFacts.zapplyZC_deny_stmt in ZD.
      rewrite (ZD _ _ _ _ HD), E1 in HG |- *.
      eapply dspecP_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      destruct MA as (DA & LA & FA). split; [| split].
      + destruct DA as [W L A0 H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + pose proof (LZE _ (zt_sys (d_t (sd_alloc_n d1 (zg_tick g')))) DslZlibS.ENOMEM LA) as LE.
        pose proof ZLiftZCFactsP.zt_set_sys_same as ZS. unfold ZLiftZCFacts.zt_set_sys_same_stmt in ZS. rewrite ZS in LE. exact LE.
      + destruct FA; constructor; cbn in *; try assumption; try lia.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_nodeny as ZN. unfold ZLiftZCFacts.zapplyZC_nodeny_stmt in ZN.
      rewrite (ZN _ _ _ _ HD), E1 in HG |- *.
      eapply dspecP_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      exact MA.
  Qed.    
End KitP.

 
 
 
Section KitL.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.                  
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.
  

  Hypothesis LZE : LI_ZT_ES_law libinv.
  #[local] Abbreviation MPL := (ArmKitL.MPL libinv).

  Theorem zliftD_mfL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemma n req garb m ->
    (forall a d2, MPL (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mfL_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecL_bind.
    { apply (zliftD_L X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (li_facts _ _ _ _ _ AM _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HQ).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HQ |- * by (rewrite Hlen; apply Nat.le_refl).
    eapply dspecL_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  Qed.

   
  Theorem zliftZC_mfL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemma n req garb m ->
    (forall a d2, MPL (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mfL_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecL_bind.
    { apply (ZLiftZCFactsP.zliftZC_L _ X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (li_facts _ _ _ _ _ AM _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    assert (E1 : zapply (rev (zg_log g')) ps (zg_tick g') d1 = sd_alloc_n d1 (zg_tick g'))
      by (apply zapply_balanced; [exact (lt_bal _ _ _ LT)| rewrite Hlen; apply Nat.le_refl]).
    assert (MA : MPL (k + n) d0 (sd_alloc_n d1 (zg_tick g'))).
    { split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
      split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
      destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia. }
    destruct (ZHooksS.has_deny (zg_log g')) eqn:HD.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_deny as ZD. unfold ZLiftZCFacts.zapplyZC_deny_stmt in ZD.
      rewrite (ZD _ _ _ _ HD), E1 in HG |- *.
      eapply dspecL_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      destruct MA as (DA & LA & FA). split; [| split].
      + destruct DA as [W L A0 H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + pose proof (LZE _ (zt_sys (d_t (sd_alloc_n d1 (zg_tick g')))) DslZlibS.ENOMEM LA) as LE.
        pose proof ZLiftZCFactsP.zt_set_sys_same as ZS. unfold ZLiftZCFacts.zt_set_sys_same_stmt in ZS. rewrite ZS in LE. exact LE.
      + destruct FA; constructor; cbn in *; try assumption; try lia.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_nodeny as ZN. unfold ZLiftZCFacts.zapplyZC_nodeny_stmt in ZN.
      rewrite (ZN _ _ _ _ HD), E1 in HG |- *.
      eapply dspecL_pre; [apply Hg| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      exact MA.
  Qed.    

  Theorem zliftD_mfLv : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                               (req garb : Z -> Z -> Z) (R : A -> Prop) (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemmaR n req garb m R ->
    (forall a d2, R a -> MPL (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb R Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT & HR).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mfL_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecL_bind.
    { apply (zliftD_L X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (li_facts _ _ _ _ _ AM _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HQ).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HQ |- * by (rewrite Hlen; apply Nat.le_refl).
    eapply dspecL_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  Qed.

   
  Theorem zliftZC_mfLv : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                               (req garb : Z -> Z -> Z) (R : A -> Prop) (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
    log_lemmaR n req garb m R ->
    (forall a d2, R a -> MPL (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC raw_malloc raw_free req garb m) g) Q.
  Proof.
    intros A B m g X k n d0 d1 req garb R Q (D1 & L1 & F1) Hk Hn Hkn Hroom LOG Hg.
    destruct (LOG (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) []) eq_refl) as (a & g' & Hrun & LT & HR).
    pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mfL_alloc_n _ _ _ F1) as Hf1.
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htk. cbn [zg_tick] in Htk.
    eapply dspecL_bind.
    { apply (ZLiftZCFactsP.zliftZC_L _ X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (li_facts _ _ _ _ _ AM _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlen & ->) & HG).
    assert (E1 : zapply (rev (zg_log g')) ps (zg_tick g') d1 = sd_alloc_n d1 (zg_tick g'))
      by (apply zapply_balanced; [exact (lt_bal _ _ _ LT)| rewrite Hlen; apply Nat.le_refl]).
    assert (MA : MPL (k + n) d0 (sd_alloc_n d1 (zg_tick g'))).
    { split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
      split; [eapply (li_vm _ _ _ _ _ AM); [exact L1| destruct d1; reflexivity| destruct d1; reflexivity| destruct d1; reflexivity]|].
      destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia. }
    destruct (ZHooksS.has_deny (zg_log g')) eqn:HD.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_deny as ZD. unfold ZLiftZCFacts.zapplyZC_deny_stmt in ZD.
      rewrite (ZD _ _ _ _ HD), E1 in HG |- *.
      eapply dspecL_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      destruct MA as (DA & LA & FA). split; [| split].
      + destruct DA as [W L A0 H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + pose proof (LZE _ (zt_sys (d_t (sd_alloc_n d1 (zg_tick g')))) DslZlibS.ENOMEM LA) as LE.
        pose proof ZLiftZCFactsP.zt_set_sys_same as ZS. unfold ZLiftZCFacts.zt_set_sys_same_stmt in ZS. rewrite ZS in LE. exact LE.
      + destruct FA; constructor; cbn in *; try assumption; try lia.
    -  
      pose proof ZLiftZCFactsP.zapplyZC_nodeny as ZN. unfold ZLiftZCFacts.zapplyZC_nodeny_stmt in ZN.
      rewrite (ZN _ _ _ _ HD), E1 in HG |- *.
      eapply dspecL_pre; [apply Hg; [exact HR|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
      exact MA.
  Qed.    
End KitL.
