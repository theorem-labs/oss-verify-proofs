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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section Mutate.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.                  
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.                  
  Variable zser_fd : zt -> Z -> list Z.                  
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.
  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).

   

  Ltac libvm Hl := eapply (li_vm _ _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].
  #[local] Abbreviation MPL := (ArmKitL.MPL libinv).
  #[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).
  #[local] Abbreviation bind_mf := (ArmKitL.bind_mf libinv).
  #[local] Abbreviation ret_mf := (ArmKitL.ret_mf libinv).
  #[local] Abbreviation MP_pc := (ArmKitL.MPL_pc libinv).
  #[local] Abbreviation dsl_u16_mf := (ArmKitL.dsl_u16_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitL.dsl_choice_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_flag_mf := (ArmKitL.dsl_flag_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_hget_mfv := (ArmKitL.dsl_hget_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_dup_mf := (ArmKitL.dsl_dup_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_fill_mf := (ArmKitL.dsl_fill_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_note_mf := (ArmKitL.dsl_note_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_hput_mf := (ArmKitL.dsl_hput_mf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_choice_mfv := (ArmKitL.dsl_choice_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_dup_mfv := (ArmKitL.dsl_dup_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation dsl_fill_mfv := (ArmKitL.dsl_fill_mfv zstepD zkill_def zkill_inf zkill_gz libinv AM).

   
  Lemma mutate_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz)
           (stQv X (fun rc d' => MPL (2 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold op_mutateS.
     
    assert (RET : forall k rc (d1 : DS) X', MPL k d0 d1 -> k <= 2 -> 0 <= rc <= 2 -> dspecL (atQ X' d1) (ret rc) (stQv X' (fun rc d' => MPL (2 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2))).
    { intros k rc d1 X' (D & L & F) Hk Hrc. eapply resQ_stQv; [apply ret_Q|]. split; [| exact Hrc]. split; [exact D|]. split; [exact L| eapply mfL_mono; [exact F| unfold GZCLOSE_TICKS_S; lia]]. }
    assert (STEP : forall {A} (m : MDP A) (g : A -> MDP Z) X' k1 (d1 : DS),
      MPL k1 d0 d1 -> (forall d, dinv d -> libinv d -> d_pc d <= d_fe d -> dspecL (atQ X' d) m (ST X' 0 d)) ->
      (forall a d2, MPL k1 d0 d2 -> dspecL (atQ X' d2) (g a) (stQv X' (fun rc d' => MPL (2 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2))) ->
      dspecL (atQ X' d1) (bindD m g) (stQv X' (fun rc d' => MPL (2 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2))).
    { intros A m g X' k1 d1 M1 Hm Hg. destruct M1 as (D1 & L1 & F1).
      eapply bind_stQ; [apply Hm; [exact D1| exact L1| destruct F1; lia]|]. intros a d2 (D2 & L2 & F2).
      apply Hg. split; [exact D2|]. split; [exact L2|]. replace k1 with (k1 + 0) by lia. eapply mfL_trans; [exact F1| exact F2| | lia]. destruct F1; lia. }
    assert (M0 : MPL 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (STEP _ _ _ X 0 d0 M0); [intros; apply dsl_flag_mf; auto|]. intros kf d1 M1.
    eapply (STEP _ _ _ X 0 d1 M1); [intros; apply dsl_choice_mf; auto|]. intros mode d2 M2.
     
    destruct M2 as (D2 & L2 & F2).
    eapply bind_stQv; [apply dsl_hget_mfv; [exact D2| exact L2| destruct F2; lia]|]. intros g d3 [(D3 & L3 & F3) Hg].
    assert (M3 : MPL 0 d0 d3) by (split; [exact D3| split; [exact L3| replace 0 with (0 + 0) by lia; eapply mfL_trans; [exact F2| exact F3| lia| lia]]]).
    destruct g as [[slot e]|]; [| apply (RET 0); [exact M3| lia| unfold DSL_SKIP, DSL_OK; lia]].
    destruct (Hg slot e eq_refl) as [Hgn Hgb].
    destruct (h_p e) as [o|] eqn:Hpe; [| apply (RET 0); [exact M3| lia| unfold DSL_SKIP, DSL_OK; lia]].
    pose proof (Hgb o eq_refl) as Hsrc.
    destruct (Z.eqb_spec (h_n e) 0) as [En|NEn]; cbv iota; [apply (RET 0); [exact M3| lia| unfold DSL_SKIP, DSL_OK; lia]|].
    eapply (STEP _ _ _ X 0 d3 M3); [intros; apply dsl_u16_mf; auto|]. intros o16 d4 M4.
    eapply (STEP _ _ _ X 0 d4 M4); [intros; apply dsl_u16_mf; auto|]. intros l16 d5 M5.
     
    destruct M5 as (D5 & L5 & F5).
    eapply bind_stQv; [apply dsl_choice_mfv; [exact D5| exact L5| destruct F5; lia]|]. intros mk d6 [Hmk (D6 & L6 & F6)].
    specialize (Hmk ltac:(discriminate)).
    assert (M6 : MPL 0 d0 d6) by (split; [exact D6| split; [exact L6| replace 0 with (0 + 0) by lia; eapply mfL_trans; [exact F5| exact F6| lia| lia]]]).
    cbv zeta.
     
    destruct M6 as (D6' & L6' & F6').
    eapply bind_stQv; [apply dsl_dup_mfv; [exact D6'| exact L6'| destruct F6'; lia]|]. intros c d7 [(D7 & L7 & F7) Hc].
    assert (M7 : MPL 0 d0 d7) by (split; [exact D7| split; [exact L7| replace 0 with (0 + 0) by lia; eapply mfL_trans; [exact F6'| exact F7| lia| lia]]]).
    destruct c as [copy|]; [| apply (RET 0); [exact M7| lia| unfold DSL_SKIP, DSL_OK; lia]].
    assert (Hcopy : Forall (fun b => 0 <= b < 256) copy).
    { rewrite (Hc copy eq_refl), repeatN_repeat. apply Forall_app. split; [apply map_byte_of_bytes| constructor]. }
     
    destruct M7 as (D7' & L7' & F7'').
    eapply (bind_stQv _ _ X _ (fun r d' => Forall (fun b => 0 <= b < 256) (fst r) /\ MPL 0 d7 d')).
    { destruct (mode =? 0)%N.
      - eapply resQ_stQv; [apply ret_Q|]. split; [| split; [exact D7'| split; [exact L7'| apply mfL_refl; [lia| destruct F7''; lia]]]].
        cbn [fst]. apply bytes_ok_set_nthN; [exact Hcopy|]. apply lxor_byte; [apply bytes_ok_nthN; [exact Hcopy| lia]| lia].
      - destruct (mode =? 2)%N.
        + cbv zeta. eapply bind_stQv; [apply dsl_fill_mfv; [exact D7'| exact L7'| destruct F7''; lia]|]. intros fb d' [[Hfb _] M'].
          eapply resQ_stQv; [apply ret_Q|]. split; [| exact M'].
          cbn [fst]. apply Forall_app. split; [apply bytes_ok_firstn; exact Hcopy|]. apply Forall_app. split; [exact Hfb| apply bytes_ok_skipn; exact Hcopy].
        + eapply resQ_stQv; [apply ret_Q|]. split; [exact Hcopy| split; [exact D7'| split; [exact L7'| apply mfL_refl; [lia| destruct F7''; lia]]]]. }
    intros [copy' lenr] d8 [Hc' M8']. cbn [fst] in Hc'.
    assert (M8 : MPL 0 d0 d8) by (destruct M8' as (D8_ & L8_ & F8_); split; [exact D8_| split; [exact L8_| replace 0 with (0 + 0) by lia; eapply mfL_trans; [exact F7''| exact F8_| lia| lia]]]).
    cbv beta iota zeta.
     
    destruct M8 as (D8 & L8 & F8).
    eapply bind_stQ; [apply dsl_note_mf; [exact D8| exact L8| destruct F8; lia| destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]|].
    intros [] d9 (D9 & L9 & F9).
    assert (F9' : mfL 1 d0 d9) by (replace 1 with (0 + 1) by lia; eapply mfL_trans; [exact F8| exact F9| lia| lia]).
    unfold zreport, dsl_report.
    eapply bind_stQ; [apply dsl_note_mf; [exact D9| exact L9| destruct F9'; lia| destruct F9'; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]|].
    intros [] d10 (D10 & L10 & F10).
    assert (F10' : mfL 2 d0 d10) by (replace 2 with (1 + 1) by lia; eapply mfL_trans; [exact F9'| exact F10| lia| lia]).
     
    assert (Hsn : 0 < h_n e) by lia.
    eapply bind_stQ.
    {  
      apply dsl_hput_mf; [exact D10| exact L10| destruct F10'; lia| destruct F10'; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                         | unfold obj_of_kind; destruct (_ =? K_ZBUF); reflexivity| destruct kf; cbv; split; discriminate| |].
      - pose proof (Z.mod_pos_bound o16 (h_n e) Hsn). destruct (mode =? 1)%N; [destruct (Z.eqb_spec (o16 mod h_n e) 0); lia| lia].
      - unfold obj_of_kind. destruct (_ =? K_ZBUF); cbn; exact Hc'. }
    intros slot' d11 (D11 & L11 & F11). eapply resQ_stQv; [apply ret_Q|].
    split; [| unfold DSL_SKIP, DSL_OK; lia]. split; [exact D11|]. split; [exact L11|]. eapply mfL_trans; [exact F10'| exact F11| unfold GZCLOSE_TICKS_S; lia| unfold GZCLOSE_TICKS_S; lia].
  Qed.

   
  Theorem mutate_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr HX. eapply mspecL_conseq; [exact (mutate_mf X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mfL_arm_frame; [exact F| cbv; discriminate].
  Qed.
End Mutate.
