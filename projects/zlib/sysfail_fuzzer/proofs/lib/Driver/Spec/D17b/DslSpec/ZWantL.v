(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation KILLP := (z_killS zkillD_defP zkillD_infP zkillD_gzP).
#[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).

 
Lemma dsl_hget_hitL : forall (X : list (bptr * Z)) (d0 : DS) kind, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget Lz kind)
         (stQv X (fun g d' => MPL 0 d0 d' /\ forall slot e, g = Some (slot, e) ->
                              (slot < 16)%N /\ e = nthN slot (d_h d') h_empty /\ h_kind e = kind)).
Proof.
  intros X d0 kind Hd Hl Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
  eapply bind_stQv; [apply (dsl_choice_XL X [] 0 d0 d0 _ (proj2 (MPXL_nil 0 d0 d0) (MPL_start d0 Hd Hl Hpc))); cbv; discriminate|].
  intros start d1 [_ M1]. apply MPXL_nil in M1.
  eapply resQ_stQv; [apply pure_Q; cbn [fst snd]; destruct (hscan _ _ _ _ _ _); reflexivity|]. cbn [fst snd].
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|] eqn:HS; cbn [fst snd].
  - split; [exact M1|]. intros slot' e E. injection E as <- <-. destruct (hscan_hit _ _ _ _ _ _ HS) as [H1 H2]. auto.
  - split; [exact M1|]. intros slot' e E. discriminate E.
Qed.

 
 
 
 
Lemma dsl_zalloc_stQZ : forall (X : list (bptr * Z)) (d0 : DS) n (K : DS -> Prop), dinv d0 -> libinvZ d0 ->
  (forall d', dinv d' -> (d' = d0 \/ exists p, d' = zalloc_push Lz n p d0) -> K d') ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) (stQ X K).
Proof.
  intros X d0 n K Hd Hl HK. eapply dspecL_post; [apply dsl_zalloc_L; [exact Hd| exact (LI_facts_ok OI_D _ Hd Hl)]|].
  intros b d s mo [(-> & Hok & -> & HG)|(-> & Hok & p & -> & HG)]; split; auto.
  - apply HK; [| right; eexists; reflexivity]. apply dinv_zalloc_push; auto.
Qed.

Lemma dsl_zalloc_mfL : forall (X : list (bptr * Z)) (d0 : DS) n, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) (ST X 0 d0).
Proof.
  intros X d0 n Hd Hl Hpc. eapply dsl_zalloc_stQZ; [exact Hd| exact Hl|]. intros d' Hd' [->|[p ->]].
  - apply MPL_start; assumption.
  - split; [exact Hd'|]. split.
    + destruct Hl as (A & B & C & D4). split; [destruct d0; exact A| split; [destruct d0; exact B| split; [destruct d0; exact C| destruct d0; exact D4]]].
    + unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.

Theorem want_def_L : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) (X : list (bptr * Z)) k (d0 d : DS), MPL k d0 d -> 0 <= k ->
  k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  dspecL (atQ X d) (want_def raw_malloc raw_free ps_so set_so_ps) (stQv X (fun w d' => MPL (k + 6 + GZCLOSE_TICKS_S) d0 d' /\ WDEF w d')).
Proof.
  intros GZ X k d0 d M Hk HK HR. pose proof HR as (P0 & HT & HO). unfold want_def.
  assert (HG15 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  destruct M as (D & L & F). pose proof (mfL_pc _ _ _ F) as Pd.
   
  eapply bind_stQv; [apply dsl_hget_hitL; [exact D| exact L| destruct F; lia]|]. intros g d1 [M1 Hg].
  assert (M1' : MPL k d0 d1) by (eapply MPL_join0; [split; [exact D| split; [exact L| exact F]]| exact M1]).
  destruct g as [[slot e]|].
  -  
    destruct (Hg slot e eq_refl) as (Hs & -> & Hk3). destruct M1' as (D1 & L1 & F1).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) (nthN slot (d_h d1) h_empty)) as Hn.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st'|g|fd]|] eqn:Hp;
      try (eapply resQ_stQv; [apply ret_Q|]; split; [split; [exact D1| split; [exact L1| eapply mfL_mono; [exact F1| lia]]]| exact I]).
    eapply resQ_stQv; [apply ret_Q|]. split; [split; [exact D1| split; [exact L1| eapply mfL_mono; [exact F1| lia]]]|].
    cbn [WDEF]. split; [exact Hs|]. split; [exact Hp|]. split; [exact Hk3|]. split; [reflexivity|].
    split; [apply Hn; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ D1)); lia|].
    exact (libinvZ_OI d1 slot _ D1 L1 Hp eq_refl).
  -  
    destruct M1' as (D1 & L1 & F1).
    eapply (bind_stQ _ _ X _ (MPL k d0)); [eapply stQ_weaken; [apply dsl_zalloc_mfL; [exact D1| exact L1| destruct F1; lia]| intros d2 M2; eapply MPL_join0; [split; [exact D1| split; [exact L1| exact F1]]| exact M2]]|].
    intros ok d2 M2. destruct ok; cbn [negb].
    2:{ eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M2| lia]| exact I]. }
     
    eapply (ArmKitL.step_mf libinvZ _ _ X k d0 d2 _ M2); [intros; apply (ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros lv d3 M3.
    eapply (ArmKitL.stepv_mf libinvZ _ _ X k d0 d3 (fun c => (8%N <> 0%N -> (c < 8)%N)) _ M3); [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ _ (AMZ GZ)); auto|]. intros bsc d4 Hbsc M4.
    specialize (Hbsc ltac:(discriminate)).
    eapply (ArmKitL.step_mf libinvZ _ _ X k d0 d4 _ M4); [intros; apply (ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros wrap d5 M5. cbv zeta.
    eapply (ArmKitL.step_mf libinvZ _ _ X k d0 d5 _ M5); [intros; apply (ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros mlc d6 M6.
    eapply (ArmKitL.step_mf libinvZ _ _ X k d0 d6 _ M6); [intros; apply (ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros stc d7 M7. cbv zeta.
     
    match goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk ?zc ?lvl ?method ?wb ?ml ?st)) _) _ =>
      eapply (zliftD_newL _ _ X k 5 d0 d7 req_fa G0 (RDf) (RDs zc lvl method wb ml st));
        [exact M7| exact Hk| lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia| exact HT| apply deflateInit2_runN| |] end.
    +  
      intros [os zr] d8 HRf M8. unfold RDf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      unfold znote. eapply (ArmKitL.note_step_mf _ _ _ _ _ (AMZ GZ) _ X (k + 5) d0 d8); [exact M8| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia|]. intros d9 M9.
      eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M9| lia]| exact I].
    +  
      intros [os zr] d8 es HRs M8. unfold RDs in HRs. cbn [fst snd] in HRs. destruct HRs as (Hbad & Hos & Hrc & Hbl & Hdl). subst os. cbv beta iota.
      unfold znote. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (k + 5) d0 d8); [exact M8| lia| destruct M8 as (_ & _ & F8); destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d9 M9; exact M9]. }
      intros [] d9 M9. rewrite Hrc, Z.eqb_refl.
      match goal with |- context [wb_of ?b ?w + WB_BIAS] => assert (Hn64 : 0 <= wb_of b w + WB_BIAS < 2^64) end.
      { match goal with |- 0 <= wb_of ?b ?w + _ < _ => pose proof (wb_of_range b w) as Hw end.
        unfold WB_BIAS. match type of Hw with ?p -> _ => assert (Hb : p); [| specialize (Hw Hb); lia] end.
        match goal with |- 8 <= (if ?c then 9 else _) <= 16 => destruct c; lia end. }
      eapply bind_stQv.
      { eapply (hput_fileXL GZ X (za_ids es) (k + 5 + 1) d0 d9 _ _ _ M9);
          [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold def_blks; cbn [length]; rewrite !length_app;
            match goal with |- (S (length (oblk (ds_window_blk ?ds)) + _) <= 5)%nat =>
              pose proof (oblk_len (ds_window_blk ds)); pose proof (oblk_len (ds_prev_blk ds));
              pose proof (oblk_len (ds_head_blk ds)); pose proof (oblk_len (ds_pending_buf_blk ds)); lia end
          | reflexivity| exact Hdl| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d10 (M10 & Hslot & HE).
      eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M10| lia]|].
      cbn [WDEF]. rewrite HE. cbn [h_p h_kind h_n]. split; [exact Hslot|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hn64| exact Hdl].
Qed.

 
Definition WDEFv (w : option defh) : Prop :=
  match w with None => True | Some (slot, hn, z, ds) => (slot < 16)%N /\ 0 <= hn < 2^64 /\ dleg ds /\ dsz ds end.
Lemma WDEF_v : forall w d, WDEF w d -> WDEFv w.
Proof. intros [[[[slot hn] z] ds]|] d; cbn; [| exact id]. intros (A & _ & _ & _ & B & C). auto. Qed.

Lemma armQ_want_def : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w, WDEFv w -> armQ X (k + 6 + GZCLOSE_TICKS_S) d0 (g w) Q) ->
  armQ X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros GZ B g X k d0 Q Hk HK HR Hg d M. eapply bind_stQv; [apply (want_def_L GZ X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. apply (Hg w (WDEF_v w d' W) d' M').
Qed.
 
Lemma armQ_want_def_st : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w d', WDEF w d' -> MPL (k + 6 + GZCLOSE_TICKS_S) d0 d' -> dspecL (atQ X d') (g w) Q) ->
  armQ X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros GZ B g X k d0 Q Hk HK HR Hg d M. eapply bind_stQv; [apply (want_def_L GZ X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. exact (Hg w d' W M').
Qed.
