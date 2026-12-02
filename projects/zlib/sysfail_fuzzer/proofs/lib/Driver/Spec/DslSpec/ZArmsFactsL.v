(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section ArmsL.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.                  
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.

  #[local] Abbreviation MPL := (ArmKitL.MPL libinv).
  #[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).
  #[local] Abbreviation ret_mf := (ArmKitL.ret_mf libinv).
  #[local] Abbreviation MPL_pc := (ArmKitL.MPL_pc libinv).
  #[local] Abbreviation step_mf := (ArmKitL.step_mf libinv).
  #[local] Abbreviation stepv_mf := (ArmKitL.stepv_mf libinv).
  #[local] Abbreviation ret_rc_mf := (ArmKitL.ret_rc_mf libinv).
  #[local] Abbreviation note_step_mf := (ArmKitL.note_step_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitL.dsl_choice_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_hget_mfv := (ArmKitL.dsl_hget_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_take_mf := (ArmKitL.dsl_take_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_bounded_mf := (ArmKitL.dsl_bounded_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_fill_mf := (ArmKitL.dsl_fill_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation tget_mfv := (ArmKitL.tget_mfv libinv).
  #[local] Abbreviation dsl_take_mfv := (ArmKitL.dsl_take_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_bounded_mfv := (ArmKitL.dsl_bounded_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_fill_mfv := (ArmKitL.dsl_fill_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).

   
  Lemma stageD_mf : forall X (d0 : DS) cap kind, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (stageD (ptr:=bptr) cap kind) (ST X 0 d0).
  Proof.
    intros X d0 cap kind Hd Hl Hpc. unfold stageD.
    assert (M0 : MPL 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros pick d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1).
    { intros d D L P. destruct (_ && _)%bool; [| apply ret_mf; auto].
      eapply bind_stQv; [apply dsl_hget_mfv; auto|]. intros g d' [M' _].
      destruct g as [[slot e]|]; [destruct (h_p e)|]; (eapply resQ_stQ; [apply ret_Q| exact M']). }
    intros r d2 M2. destruct r as [bs|].
    - destruct M2 as (D2 & L2 & F2). eapply resQ_stQ; [apply ret_Q|]. split; [exact D2| split; [exact L2| exact F2]].
    - destruct (pick =? 1)%N.
      + destruct M2 as (D2 & L2 & F2). eapply stQ_weaken; [apply dsl_take_mf; [exact D2| exact L2| destruct F2; lia]|].
        intros d (D & L & F). split; [exact D|]. split; [exact L|]. replace 0 with (0 + 0) by lia. eapply mfL_trans; [exact F2| exact F| lia| lia].
      + eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_bounded_mf; auto|]. intros n d3 M3.
        destruct (n =? 0)%N.
        * destruct M3 as (D3 & L3 & F3). eapply resQ_stQ; [apply ret_Q|]. split; [exact D3| split; [exact L3| exact F3]].
        * destruct M3 as (D3 & L3 & F3). eapply stQ_weaken; [apply dsl_fill_mf; [exact D3| exact L3| destruct F3; lia]|].
          intros d (D & L & F). split; [exact D|]. split; [exact L|]. replace 0 with (0 + 0) by lia. eapply mfL_trans; [exact F3| exact F| lia| lia].
  Qed.

  

  Lemma stageD_mfv : forall X (d0 : DS) cap kind, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (stageD (ptr:=bptr) cap kind)
           (stQv X (fun bs d' => (Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat) /\ MPL 0 d0 d')).
  Proof.
    intros X d0 cap kind Hd Hl Hpc. unfold stageD.
    assert (M0 : MPL 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    assert (JOIN : forall k (d1 d2 : DS), MPL k d0 d1 -> MPL 0 d1 d2 -> MPL k d0 d2).
    { intros k d1 d2 (D1 & L1 & F1) (D2 & L2 & F2). split; [exact D2|]. split; [exact L2|]. replace k with (k + 0) by lia.
      eapply mfL_trans; [exact F1| exact F2| destruct F1; lia| lia]. }
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros pick d1 M1.
     
    eapply (bind_stQv _ _ X _ (fun r d2 => (forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat) /\ MPL 0 d0 d2)).
    { destruct M1 as (D1 & L1 & F1). destruct (_ && _)%bool.
      - eapply bind_stQv; [apply dsl_hget_mfv; [exact D1| exact L1| destruct F1; lia]|]. intros g d' [M' Hg].
        assert (M'' : MPL 0 d0 d') by (apply (JOIN 0 d1 d'); [split; [exact D1| split; [exact L1| exact F1]]| exact M']).
        destruct g as [[slot e]|].
        + destruct (Hg slot e eq_refl) as [_ Hgb]. destruct (h_p e) as [o|] eqn:Hpe.
          * eapply resQ_stQv; [apply ret_Q|]. split; [| exact M'']. intros bs E. injection E as <-.
            split; [unfold zfirstn; apply bytes_ok_firstn; exact (Hgb o eq_refl)|].
            unfold zfirstn. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); lia.
          * eapply resQ_stQv; [apply ret_Q|]. split; [intros bs E; discriminate E| exact M''].
        + eapply resQ_stQv; [apply ret_Q|]. split; [intros bs E; discriminate E| exact M''].
      - eapply resQ_stQv; [apply ret_Q|]. split; [intros bs E; discriminate E| split; [exact D1| split; [exact L1| exact F1]]]. }
    intros r d2 [Hr M2]. destruct r as [bs|].
    - destruct M2 as (D2 & L2 & F2). eapply resQ_stQv; [apply ret_Q|]. split; [exact (Hr bs eq_refl)| split; [exact D2| split; [exact L2| exact F2]]].
    - destruct (pick =? 1)%N.
      + destruct M2 as (D2 & L2 & F2). eapply stQv_weaken; [apply dsl_take_mfv; [exact D2| exact L2| destruct F2; lia]|].
        intros bs d [Hv M]. split; [exact Hv|]. apply (JOIN 0 d2 d); [split; [exact D2| split; [exact L2| exact F2]]| exact M].
      + destruct M2 as (D2 & L2 & F2).
        eapply bind_stQv; [apply dsl_bounded_mfv; [exact D2| exact L2| destruct F2; lia]|]. intros n d3 [Hn M3].
        assert (M3' : MPL 0 d0 d3) by (apply (JOIN 0 d2 d3); [split; [exact D2| split; [exact L2| exact F2]]| exact M3]).
        destruct (N.eqb_spec n 0) as [->|Hn0].
        * eapply resQ_stQv; [apply ret_Q|]. split; [split; [constructor| cbn; lia]| exact M3'].
        * destruct M3' as (D3 & L3 & F3). eapply stQv_weaken; [apply dsl_fill_mfv; [exact D3| exact L3| destruct F3; lia]|].
          intros bs d [[Hb Hlen] M]. split; [| apply (JOIN 0 d3 d); [split; [exact D3| split; [exact L3| exact F3]]| exact M]].
          split; [exact Hb| rewrite Hlen; lia].
  Qed.

   
  Lemma checksum_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (opD_checksum (ptr:=bptr) ps_so set_so_ps) (stQv X (fun rc d' => MPL 3 d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold opD_checksum.
    assert (M0 : MPL 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; eapply dspecL_post; [apply tget_mfv; auto| intros a dd s mo [[_ M] G]; split; [exact M| exact G]]|]. intros t d1 M1.
    destruct (negb (zt_in_ok t)); [apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]|].
    eapply (step_mf _ _ X 0 d0 d1 _ M1); [intros; apply stageD_mf; auto|]. intros inb d2 M2.
    eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_bounded_mf; auto|]. intros ct d3 M3. cbv zeta.
    unfold znote.
    eapply (note_step_mf _ X 0 d0 d3); [exact M3| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d4 M4.
    eapply (note_step_mf _ X 1 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d5 M5.
    eapply (note_step_mf _ X 2 d0 d5); [exact M5| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d6 M6.
    apply (ret_rc_mf X 3); [exact M6| lia| unfold DSL_OK; lia].
  Qed.

   
  Theorem checksum_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (opD_checksum (ptr:=bptr) ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr HX. eapply mspecL_conseq; [exact (checksum_mf X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mfL_arm_frame; [exact F| cbv; discriminate].
  Qed.
End ArmsL.
