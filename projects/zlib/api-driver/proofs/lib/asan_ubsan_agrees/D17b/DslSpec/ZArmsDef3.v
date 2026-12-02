(* [comment removed for export]



 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** the run lemma of the arm's Init call: the default-parameter branch is deflateInit2_ too *)
Lemma def_new_runN : forall (plain : bool) zc level wb ml st,
  run_lemmaN 5 req_fa G0
    (fun hk => if plain then deflateInit2_m hk zc level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY else deflateInit2_m hk zc level Z_DEFLATED wb ml st)
    (RDf) (if plain then RDs zc level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY else RDs zc level Z_DEFLATED wb ml st).
Proof. intros plain zc level wb ml st. destruct plain; apply deflateInit2_runN. Qed.

Section P.
  Theorem arm3_P : armPZ 3%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_new. unfold note_msg.
    apply (armG_specP X 8 d0 _ D L P); [cbv; discriminate|].
    do 3 astep.
    (* base with its range *)
    apply (armG_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitP.dsl_choice_mfv _ _ _ _ AMZ); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    asteps. apply armG_zalloc; intros ok. asteps.
    intros d1 M1.
    lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => if ?pl then deflateInit2_m hk ?zc ?lv _ _ _ _ else deflateInit2_m hk _ _ _ ?wb ?ml ?st)) _) _ =>
      eapply (zliftD_new _ _ X 0 5 d0 d1 req_fa G0 RDf _);
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (def_new_runN pl zc lv wb ml st)| |] end.
    - (* failure: balanced *)
      intros [os zr] d2 HRf M2. unfold RDf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 5) d0 m Q) by exact (G d M2) end.
      asteps.
    - (* [comment removed for export] *)
      intros [os zr] d2 es HRs M2.
      lazymatch type of HRs with (if ?pl then _ else _) _ _ _ =>
        assert (HRs' : exists ds, os = Some ds /\ zr_rc zr = Z_OK /\ def_blks ds = za_ids es /\ dleg ds /\ dsz ds)
          by (destruct pl; unfold RDs in HRs; cbn [fst snd] in HRs; destruct HRs as (_ & Hos & Hrc & Hbl & Hdl); eexists; eauto) end.
      clear HRs. destruct HRs' as (ds & -> & Hrc & Hbl & Hdl). cbv beta iota. rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 5) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?w + WB_BIAS] => assert (Hn64 : 0 <= w + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else wb_of ?b ?w) + _ < _ =>
          pose proof (wb_of_range b w ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stGv.
      { eapply (hput_fileX X (za_ids es) (0 + 5 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact Hdl| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End P.

Section L.
  Theorem arm3_L : armLZ 3%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_new. unfold note_msg.
    apply (armQ_specL X 8 d0 _ D L P HX); [cbv; discriminate|].
    do 3 lstep.
    (* base with its range *)
    apply (armQ_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ AMZ); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    lsteps. apply armQ_zalloc; intros ok. lsteps.
    intros d1 M1.
    lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => if ?pl then deflateInit2_m hk ?zc ?lv _ _ _ _ else deflateInit2_m hk _ _ _ ?wb ?ml ?st)) _) _ =>
      eapply (zliftD_newL _ _ X 0 5 d0 d1 req_fa G0 RDf _);
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (def_new_runN pl zc lv wb ml st)| |] end.
    - (* failure: balanced *)
      intros [os zr] d2 HRf M2. unfold RDf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 5) d0 m Q) by exact (G d M2) end.
      lsteps.
    - (* [comment removed for export] *)
      intros [os zr] d2 es HRs M2.
      lazymatch type of HRs with (if ?pl then _ else _) _ _ _ =>
        assert (HRs' : exists ds, os = Some ds /\ zr_rc zr = Z_OK /\ def_blks ds = za_ids es /\ dleg ds /\ dsz ds)
          by (destruct pl; unfold RDs in HRs; cbn [fst snd] in HRs; destruct HRs as (_ & Hos & Hrc & Hbl & Hdl); eexists; eauto) end.
      clear HRs. destruct HRs' as (ds & -> & Hrc & Hbl & Hdl). cbv beta iota. rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 5) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?w + WB_BIAS] => assert (Hn64 : 0 <= w + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else wb_of ?b ?w) + _ < _ =>
          pose proof (wb_of_range b w ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stQv.
      { eapply (hput_fileXL X (za_ids es) (0 + 5 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact Hdl| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End L.
