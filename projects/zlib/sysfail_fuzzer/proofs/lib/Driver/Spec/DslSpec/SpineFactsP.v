(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                  
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RefuseDFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift SysOkD GzModeTie GzTieD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD DriverDFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section SpineP.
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
  

  Hypothesis H27 : forall (d : dstate bptr zt zobj) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  

  Hypothesis KSW : forall k, (k < 59)%N -> k <> 27%N ->
    SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d))) (zstepD k).
  Hypothesis KSW27 : SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
  Hypothesis PS_OF : forall d, dinv d -> arm_room d -> libinv d -> SysState.sys_wf (zt_sys (d_t d)) -> DinvLift.DPRE d.
  Hypothesis KSWK_def : forall i z ds, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds)) (fun d => zkill_def z ds (hclr i d)).
  Hypothesis KSWK_inf : forall i z st, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st)) (fun d => zkill_inf z st (hclr i d)).
  Hypothesis KSWK_gz : forall i g, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) (fun d => zkill_gz g (hclr i d)).
  

  Hypothesis KTIE : forall k, (k < 59)%N -> k <> 27%N ->
    GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d)) (zstepD k).
  Hypothesis KTIE27 : GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
  

  Hypothesis KRUN27 : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d)
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz)
    (fun _ d' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d').

  #[local] Abbreviation TGT := (zlib_targetSP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).
  Implicit Types (d : DS).
   
  #[local] Abbreviation dinv2 := (SpinePure.dinv2 libinv).
  #[local] Abbreviation LI := (SpinePure.LI libinv).
  #[local] Abbreviation ginv := (SpinePure.ginv libinv).
  #[local] Abbreviation rinit_post := (SpinePure.rinit_post libinv).
  #[local] Abbreviation rbody_post := (SpinePure.rbody_post libinv).
  #[local] Abbreviation dinv_fresh := (SpinePure.dinv_fresh zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd libinv).
  #[local] Abbreviation summary_state := (SpinePure.summary_state zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation zlength_summary_lineD := (SpinePure.zlength_summary_lineD zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation libinv_vf := (SpinePure.libinv_vf zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation libinv_fresh := (SpinePure.libinv_fresh zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd libinv AM).
  #[local] Abbreviation libinv_empty_t := (SpinePure.libinv_empty_t zstepD zkill_def zkill_inf zkill_gz libinv AM).
  #[local] Abbreviation libinv_zalloc_push := (SpinePure.libinv_zalloc_push zstepD zkill_def zkill_inf zkill_gz libinv AM).
   
  Ltac dinv_by Hd :=
    let W := fresh "W" in
    destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
  Ltac libvm Hl := eapply (li_vm _ _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].

  

  #[local] Abbreviation RUNS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok.
  #[local] Abbreviation GZSM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX.
  Lemma runs_h : forall s (d d' : DS), d_h d' = d_h d -> RUNS s d -> RUNS s d'.
  Proof using Type. intros s d d' E H slot g Hg. rewrite E in Hg. exact (H slot g Hg). Qed.
  Lemma runs_mono : forall s s' (d : DS), s <= s' -> RUNS s d -> RUNS s' d.
  Proof using Type.
    intros s s' d Hs H slot g Hg. destruct (H slot g Hg) as [L B]. split; [exact L|].
    assert (HS : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP; apply Z.pow_nonneg; lia).
    nia.
  Qed.
  Lemma runs_empty : forall s (d : DS), slots_empty d -> RUNS s d.
  Proof using Type.
    intros s d HE slot g Hg. unfold slots_empty in HE. rewrite HE, KitFacts.repeatN_repeat, nthN_nth, nth_repeat in Hg.
    cbn in Hg. discriminate Hg.
  Qed.
  Lemma runs_tall_and : forall {A} (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState) s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT P m (fun _ d' => RUNS s d') -> P d -> mspecP Pre (m d) Q ->
    mspecP Pre (m d) (fun r st mo => Q r st mo /\ RUNS s (snd r)).
  Proof using Type.
    intros A P m d Pre Q s K Hd H.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall Pre (m d) Q
             (fun p => RUNS s (snd (fst p))) H (fun st => K d st Hd)).
  Qed.

   
  Lemma at_mspecP : forall {A} (m : MDP A) X (d0 : DS) (Q : A * DS -> assn PState),
    mspecP (GI (dheld d0 ++ X)) (m d0) Q -> dspecP (atG X d0) m (fun a d s mo => Q (a, d) s mo).
  Proof. intros A m X d0 Q Hm d s mo [-> HG]. eapply etwfP_mono; [exact (Hm s mo HG)|]. intros [[a dd] s'] mo'; cbn; auto. Qed.

   
   
   
  

  Lemma z_killD_G : forall X (d0 : DS) slot e, dinv d0 -> libinv d0 -> nthN slot (d_h d0) h_empty = e ->
    dinv (hclr slot d0) -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecP (atG X (hclr slot d0)) (KILL (h_kind e) (h_p e) (h_n e))
           (stG X (fun d' => dinv2 d' /\ (kill_frame (hclr slot d0) d' \/ kill_frame_gz (hclr slot d0) d'))).
  Proof.
    intros X d0 slot e Hd Hl He Hdc Hroom. unfold z_killS.
    assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
    assert (NL : lib_payload (h_p e) = false -> libinv (hclr slot d0)) by (intros Hp; apply (li_clear _ _ _ _ _ AM); [exact Hl| rewrite He; exact Hp]).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep.
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        apply (ak_specP_def _ _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| left; exact H3]| exact HG].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        apply (ak_specP_inf _ _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| left; exact H3]| exact HG].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        apply (ak_specP_gz _ _ _ _ _ AM); [exact Hd| exact Hl| exact Hroom| rewrite He; exact Ep].
      + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| right; exact H3]| exact HG].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  Qed.

   
  Lemma z_killD_Gw : forall X (d0 : DS) slot e, dinv d0 -> libinv d0 -> nthN slot (d_h d0) h_empty = e ->
    dinv (hclr slot d0) -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 -> SysOkD.sys_ok (zt_sys (d_t d0)) ->
    dspecP (atG X (hclr slot d0)) (KILL (h_kind e) (h_p e) (h_n e))
           (stG X (fun d' => (dinv2 d' /\ (kill_frame (hclr slot d0) d' \/ kill_frame_gz (hclr slot d0) d'))
                             /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros X d0 slot e Hd Hl He Hdc Hroom Hw. unfold z_killS.
    assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
    assert (NL : lib_payload (h_p e) = false -> libinv (hclr slot d0)) by (intros Hp; apply (li_clear _ _ _ _ _ AM); [exact Hl| rewrite He; exact Hp]).
    assert (Hwc : SysOkD.sys_ok (zt_sys (d_t (hclr slot d0)))) by (destruct d0; exact Hw).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep.
    - eapply resG_stG; [apply ret_G|]. split; [split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0]| exact Hwc].
    - eapply resG_stG; [apply ret_G|]. split; [split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0]| exact Hwc].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        eapply (SysOkD.sysok_tall_and _ (fun d => zkill_def z ds (hclr slot d)) d0 _ _ (KSWK_def slot z ds));
          [split; [exact Hw| split; [exact Hd| split; [exact Hl| rewrite He; exact Ep]]]|].
        apply (ak_specP_def _ _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo ((HG & H1 & H2 & H3) & H4); cbn in *.
        split; [split; [split; [split; assumption| left; exact H3]| exact H4]| exact HG].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        eapply (SysOkD.sysok_tall_and _ (fun d => zkill_inf z st (hclr slot d)) d0 _ _ (KSWK_inf slot z st));
          [split; [exact Hw| split; [exact Hd| split; [exact Hl| rewrite He; exact Ep]]]|].
        apply (ak_specP_inf _ _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo ((HG & H1 & H2 & H3) & H4); cbn in *.
        split; [split; [split; [split; assumption| left; exact H3]| exact H4]| exact HG].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        eapply (SysOkD.sysok_tall_and _ (fun d => zkill_gz g (hclr slot d)) d0 _ _ (KSWK_gz slot g));
          [split; [exact Hw| split; [exact Hd| split; [exact Hl| rewrite He; exact Ep]]]|].
        apply (ak_specP_gz _ _ _ _ _ AM); [exact Hd| exact Hl| exact Hroom| rewrite He; exact Ep].
      + intros [] d s mo ((HG & H1 & H2 & H3) & H4); cbn in *.
        split; [split; [split; [split; assumption| right; exact H3]| exact H4]| exact HG].
    - eapply resG_stG; [apply ret_G|]. split; [split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0]| exact Hwc].
    - eapply resG_stG; [apply ret_G|]. split; [split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0]| exact Hwc].
  Qed.

  Lemma dsl_hclear_G : forall X (d0 : DS) slot, dinv d0 -> libinv d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecP (atG X d0) (dsl_hclear KILL slot) (stG X (fun d' => dinv2 d' /\ hclear_rel slot d0 d')).
  Proof.
    intros X d0 slot Hd Hl Hroom. unfold dsl_hclear.
    eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
    destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
      rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
      + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
      + apply nth_overflow. lia.
    - eapply bind_G; [apply modify_G; reflexivity|]. fold (hclr slot d0).
      eapply stG_weaken; [eapply z_killD_G; [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd| exact Hroom]|].
      intros d [H1 H2]. split; [exact H1| right; auto].
  Qed.

  Lemma dsl_hclear_Gw : forall X (d0 : DS) slot, dinv d0 -> libinv d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    SysOkD.sys_ok (zt_sys (d_t d0)) ->
    dspecP (atG X d0) (dsl_hclear KILL slot) (stG X (fun d' => (dinv2 d' /\ hclear_rel slot d0 d') /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros X d0 slot Hd Hl Hroom Hw. unfold dsl_hclear.
    eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
    destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
    - eapply resG_stG; [apply ret_G|]. split; [split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]]| exact Hw].
      rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
      + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
      + apply nth_overflow. lia.
    - eapply bind_G; [apply modify_G; reflexivity|]. fold (hclr slot d0).
      eapply stG_weaken; [eapply z_killD_Gw; [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd| exact Hroom| exact Hw]|].
      intros d [[H1 H2] H3]. split; [split; [exact H1| right; auto]| exact H3].
  Qed.

   
  Lemma clear_kindD_G : forall X (d0 : DS) k, dinv2 d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S * 16 < 2^31 ->
    dspecP (atG X d0) (clear_kindD TGT k) (stG X (fun d' => dinv2 d' /\ td_keep (GZCLOSE_TICKS_S * 16) d0 d')).
  Proof.
    intros X d0 k [Hd Hl] Hroom. unfold clear_kindD. eapply bind_stG.
    - apply (mrep_stG _ X (fun j d => dinv2 d /\ td_keep (GZCLOSE_TICKS_S * Z.of_N j) d0 d));
        [| split; [split; [exact Hd| exact Hl]| apply td_keep_refl; unfold GZCLOSE_TICKS_S; lia]].
      intros j d Hj [[Hdj Hlj] Kj].
      assert (Hj' : (j < 16)%N) by exact Hj.
      eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
      destruct (h_kind (nthN j (d_h d) h_empty) =? k).
      + assert (Hr : d_alloc_n d + GZCLOSE_TICKS_S < 2^31)
          by (destruct Kj as [KA _]; unfold GZCLOSE_TICKS_S in *; lia).
        eapply stG_weaken; [apply dsl_hclear_G; [exact Hdj| exact Hlj| exact Hr]|]. intros d' [H1 H2]. split; [exact H1|].
        eapply td_keep_mono; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H2]|].
        rewrite N2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
      + eapply resG_stG; [apply ret_G| split; [split; [exact Hdj| exact Hlj]|]].
        eapply td_keep_mono; [exact Kj|]. rewrite N2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
    - intros _ d1 H1. eapply resG_stG; [apply ret_G| exact H1].
  Qed.

  Lemma clear_kinds_descD_G : forall X k (d0 : DS), dinv2 d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S * 16 * Z.of_nat k < 2^31 ->
    dspecP (atG X d0) (clear_kinds_descD TGT k) (stG X (fun d' => dinv2 d' /\ td_keep (GZCLOSE_TICKS_S * 16 * Z.of_nat k) d0 d')).
  Proof.
    intros X k. induction k as [|k IH]; intros d0 Hd Hroom; cbn [clear_kinds_descD].
    - eapply resG_stG; [apply ret_G| split; [exact Hd| apply td_keep_refl; unfold GZCLOSE_TICKS_S; lia]].
    - eapply bind_stG; [apply clear_kindD_G; [exact Hd| rewrite Nat2Z.inj_succ in Hroom; unfold GZCLOSE_TICKS_S in *; lia]|].
      intros _ d1 [H1 K1].
      assert (Hr1 : d_alloc_n d1 + GZCLOSE_TICKS_S * 16 * Z.of_nat k < 2^31)
        by (destruct K1 as [KA _]; rewrite Nat2Z.inj_succ in Hroom; unfold GZCLOSE_TICKS_S in *; lia).
      eapply stG_weaken; [apply IH; [exact H1| exact Hr1]|]. intros d [H2 K2]. split; [exact H2|].
      eapply td_keep_mono; [eapply td_keep_trans; [exact K1| exact K2]|]. rewrite Nat2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
  Qed.

  Lemma teardownD_G : forall X (d0 : DS), dinv2 d0 -> d_alloc_n d0 + TD_TICKS_S < 2^31 ->
    dspecP (atG X d0) (teardownD TGT) (stG X (fun d' => dinv2 d' /\ td_keep TD_TICKS_S d0 d' /\ slots_empty d')).
  Proof.
    intros X d0 Hd Hroom. unfold teardownD.
    eapply bind_stG; [apply clear_kinds_descD_G; [exact Hd| cbn -[Z.add Z.mul Z.pow]; unfold GZCLOSE_TICKS_S, TD_TICKS_S in *; lia]|].
    intros _ d1 [H1 K1].
    assert (K1' : td_keep (GZCLOSE_TICKS_S * 16 * 64) d0 d1) by exact K1.
    eapply bind_stG.
    - apply (mrep_stG _ X (fun i d => dinv2 d /\ td_keep (GZCLOSE_TICKS_S * 16 * 64 + GZCLOSE_TICKS_S * Z.of_N i) d0 d
                                     /\ length (d_h d) = 16%nat /\ forall j, (j < i)%N -> nthN j (d_h d) h_empty = h_empty)).
      + intros j d Hj ([Hdj Hlj] & Kj & Lj & Ej).
        assert (Hj' : (j < 16)%N) by exact Hj.
        assert (Hr : d_alloc_n d + GZCLOSE_TICKS_S < 2^31)
          by (destruct Kj as [KA _]; unfold GZCLOSE_TICKS_S, TD_TICKS_S in *; lia).
        eapply stG_weaken; [apply dsl_hclear_G; [exact Hdj| exact Hlj| exact Hr]|]. intros d' [H2 H3]. split; [exact H2|].
        destruct (hclear_rel_slots _ _ _ H3) as (S1 & S2 & S3).
        split; [eapply td_keep_mono; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H3]|];
                rewrite N2Z.inj_succ; unfold GZCLOSE_TICKS_S; lia|].
        split; [rewrite S3; exact Lj|].
        intros j' Hj'0. destruct (N.eq_dec j' j) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Ej. lia.
      + split; [exact H1|]. split; [eapply td_keep_mono; [exact K1'| cbn; lia]|].
        split; [exact (vw_h_len _ (di_wf _ (proj1 H1)))| intros j Hj; lia].
    - intros _ d2 (H2 & K2 & L2 & E2). eapply resG_stG; [apply ret_G|]. split; [exact H2|].
      split; [eapply td_keep_mono; [exact K2| cbn; unfold GZCLOSE_TICKS_S, TD_TICKS_S; lia]|].
      apply slots_empty_of; [exact L2| exact E2].
  Qed.

   
  Lemma clear_kindD_Gw : forall X (d0 : DS) k, dinv2 d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S * 16 < 2^31 ->
    SysOkD.sys_ok (zt_sys (d_t d0)) ->
    dspecP (atG X d0) (clear_kindD TGT k)
           (stG X (fun d' => (dinv2 d' /\ td_keep (GZCLOSE_TICKS_S * 16) d0 d') /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros X d0 k [Hd Hl] Hroom Hw. unfold clear_kindD. eapply bind_stG.
    - apply (mrep_stG _ X (fun j d => (dinv2 d /\ td_keep (GZCLOSE_TICKS_S * Z.of_N j) d0 d) /\ SysOkD.sys_ok (zt_sys (d_t d))));
        [| split; [split; [split; [exact Hd| exact Hl]| apply td_keep_refl; unfold GZCLOSE_TICKS_S; lia]| exact Hw]].
      intros j d Hj [[[Hdj Hlj] Kj] Wj].
      assert (Hj' : (j < 16)%N) by exact Hj.
      eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
      destruct (h_kind (nthN j (d_h d) h_empty) =? k).
      + assert (Hr : d_alloc_n d + GZCLOSE_TICKS_S < 2^31)
          by (destruct Kj as [KA _]; unfold GZCLOSE_TICKS_S in *; lia).
        eapply stG_weaken; [apply dsl_hclear_Gw; [exact Hdj| exact Hlj| exact Hr| exact Wj]|].
        intros d' [[H1 H2] H3]. split; [split; [exact H1|]| exact H3].
        eapply td_keep_mono; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H2]|].
        rewrite N2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
      + eapply resG_stG; [apply ret_G| split; [split; [split; [exact Hdj| exact Hlj]|]| exact Wj]].
        eapply td_keep_mono; [exact Kj|]. rewrite N2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
    - intros _ d1 H1. eapply resG_stG; [apply ret_G| exact H1].
  Qed.

  Lemma clear_kinds_descD_Gw : forall X k (d0 : DS), dinv2 d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S * 16 * Z.of_nat k < 2^31 ->
    SysOkD.sys_ok (zt_sys (d_t d0)) ->
    dspecP (atG X d0) (clear_kinds_descD TGT k)
           (stG X (fun d' => (dinv2 d' /\ td_keep (GZCLOSE_TICKS_S * 16 * Z.of_nat k) d0 d') /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros X k. induction k as [|k IH]; intros d0 Hd Hroom Hw; cbn [clear_kinds_descD].
    - eapply resG_stG; [apply ret_G| split; [split; [exact Hd| apply td_keep_refl; unfold GZCLOSE_TICKS_S; lia]| exact Hw]].
    - eapply bind_stG; [apply clear_kindD_Gw; [exact Hd| rewrite Nat2Z.inj_succ in Hroom; unfold GZCLOSE_TICKS_S in *; lia| exact Hw]|].
      intros _ d1 [[H1 K1] W1].
      assert (Hr1 : d_alloc_n d1 + GZCLOSE_TICKS_S * 16 * Z.of_nat k < 2^31)
        by (destruct K1 as [KA _]; rewrite Nat2Z.inj_succ in Hroom; unfold GZCLOSE_TICKS_S in *; lia).
      eapply stG_weaken; [apply IH; [exact H1| exact Hr1| exact W1]|].
      intros d [[H2 K2] W2]. split; [split; [exact H2|]| exact W2].
      eapply td_keep_mono; [eapply td_keep_trans; [exact K1| exact K2]|]. rewrite Nat2Z.inj_succ. unfold GZCLOSE_TICKS_S. lia.
  Qed.

  Lemma teardownD_Gw : forall X (d0 : DS), dinv2 d0 -> d_alloc_n d0 + TD_TICKS_S < 2^31 -> SysOkD.sys_ok (zt_sys (d_t d0)) ->
    dspecP (atG X d0) (teardownD TGT)
           (stG X (fun d' => (dinv2 d' /\ td_keep TD_TICKS_S d0 d' /\ slots_empty d') /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros X d0 Hd Hroom Hw. unfold teardownD.
    eapply bind_stG; [apply clear_kinds_descD_Gw; [exact Hd| cbn -[Z.add Z.mul Z.pow]; unfold GZCLOSE_TICKS_S, TD_TICKS_S in *; lia| exact Hw]|].
    intros _ d1 [[H1 K1] W1].
    assert (K1' : td_keep (GZCLOSE_TICKS_S * 16 * 64) d0 d1) by exact K1.
    eapply bind_stG.
    - apply (mrep_stG _ X (fun i d => (dinv2 d /\ td_keep (GZCLOSE_TICKS_S * 16 * 64 + GZCLOSE_TICKS_S * Z.of_N i) d0 d
                                     /\ length (d_h d) = 16%nat /\ forall j, (j < i)%N -> nthN j (d_h d) h_empty = h_empty)
                                     /\ SysOkD.sys_ok (zt_sys (d_t d)))).
      + intros j d Hj [([Hdj Hlj] & Kj & Lj & Ej) Wj].
        assert (Hj' : (j < 16)%N) by exact Hj.
        assert (Hr : d_alloc_n d + GZCLOSE_TICKS_S < 2^31)
          by (destruct Kj as [KA _]; unfold GZCLOSE_TICKS_S, TD_TICKS_S in *; lia).
        eapply stG_weaken; [apply dsl_hclear_Gw; [exact Hdj| exact Hlj| exact Hr| exact Wj]|].
        intros d' [[H2 H3] W3]. split; [split; [exact H2|]| exact W3].
        destruct (hclear_rel_slots _ _ _ H3) as (S1 & S2 & S3).
        split; [eapply td_keep_mono; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H3]|];
                rewrite N2Z.inj_succ; unfold GZCLOSE_TICKS_S; lia|].
        split; [rewrite S3; exact Lj|].
        intros j' Hj'0. destruct (N.eq_dec j' j) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Ej. lia.
      + split; [split; [exact H1|]| exact W1]. split; [eapply td_keep_mono; [exact K1'| cbn; lia]|].
        split; [exact (vw_h_len _ (di_wf _ (proj1 H1)))| intros j Hj; lia].
    - intros _ d2 [(H2 & K2 & L2 & E2) W2]. eapply resG_stG; [apply ret_G|]. split; [split; [exact H2|]| exact W2].
      split; [eapply td_keep_mono; [exact K2| cbn; unfold GZCLOSE_TICKS_S, TD_TICKS_S; lia]|].
      apply slots_empty_of; [exact L2| exact E2].
  Qed.

  #[local] Abbreviation VF X k c f d0 := (stG X (vf k c f d0)).

  Lemma bind_vf : forall {A B} (m : MDP A) (g : A -> MDP B) X k1 c1 f1 k2 c2 f2 (d0 : DS),
    dspecP (atG X d0) m (VF X k1 c1 f1 d0) ->
    (forall a d1, vf k1 c1 f1 d0 d1 -> dspecP (atG X d1) (g a) (VF X k2 c2 f2 d1)) ->
    0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
    dspecP (atG X d0) (bindD m g) (VF X (k1 + k2) (c1 + c2) (f1 + f2) d0).
  Proof.
    intros A B m g X k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stG; [exact Hm|]. intros a d1 V1.
    eapply stG_weaken; [apply Hg; exact V1|]. intros d V2. eapply vf_trans; eauto.
  Qed.

  Lemma weaken_vf : forall {A} (m : MDP A) X k c f k' c' f' (d0 : DS),
    dspecP (atG X d0) m (VF X k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecP (atG X d0) m (VF X k' c' f' d0).
  Proof. intros A m X k c f k' c' f' d0 Hm Hk Hc Hf. eapply stG_weaken; [exact Hm|]. intros d V. eapply vf_mono; eauto. Qed.

  Lemma pure_vf : forall {A} (g : DS -> A * DS) X (d0 : DS),
    vf 0 0 0 d0 (snd (g d0)) -> dspecP (atG X d0) (pureD g) (VF X 0 0 0 d0).
  Proof.
    intros A g X d0 V. eapply resG_stG; [apply pure_G; apply (vf_dheld 0 0 0); exact V| exact V].
  Qed.

  Lemma same_vf : forall {A} (m : MDP A) X (a : A) (d0 : DS),
    dspecP (atG X d0) m (resG X a d0) -> dspecP (atG X d0) m (VF X 0 0 0 d0).
  Proof. intros A m X a d0 Hm. eapply resG_stG; [exact Hm| apply vf_refl; lia]. Qed.

  Lemma ret_vf : forall {A} (a : A) X (d0 : DS), dspecP (atG X d0) (ret a) (VF X 0 0 0 d0).
  Proof. intros A a X d0. eapply same_vf. apply ret_G. Qed.

  Lemma getD_vf : forall X (d0 : DS), dspecP (atG X d0) getD (VF X 0 0 0 d0).
  Proof. intros X d0. eapply same_vf. apply getD_G. Qed.

   
  Ltac vf_by_cases d0 :=
    destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

  Lemma dsl_u8_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u8 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof.
    intros X d0. unfold dsl_u8. apply pure_vf. cbn [snd].
    destruct (d_fe d0 <=? d_pc d0) eqn:E; [apply vf_refl; lia|]. apply Z.leb_gt in E. destruct d0; cbn in E |- *.
    constructor; cbn; try reflexivity; try lia. exists []; reflexivity.
  Qed.

  

   
  Ltac vatom_basic :=
    idtac;
    lazymatch goal with
    | |- dspecP _ (pureD _) _ => fail
    | |- dspecP _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecP _ (ret _) _ => apply ret_vf
    | |- dspecP _ (retD _) _ => apply ret_vf
    | |- dspecP _ getD _ => apply getD_vf
    end.
  Ltac vchain_with atom :=
    cbv beta;
    lazymatch goal with
    | |- dspecP _ (bindD _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- dspecP _ (bind _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- _ => atom
    end.
  Ltac vsolve_with atom := eapply weaken_vf; [ vchain_with atom | cbn; lia | cbn; lia | cbn; lia ].

  Lemma dsl_u16_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u16 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u16. vsolve_with vatom_basic. Qed.

  Ltac vatom2 := idtac; lazymatch goal with |- dspecP _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf | |- _ => vatom_basic end.
  Lemma dsl_u32_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u32 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u32. vsolve_with vatom2. Qed.

  Ltac vatom3 := idtac; lazymatch goal with |- dspecP _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf | |- _ => vatom2 end.
  Lemma dsl_u64_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u64 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u64. vsolve_with vatom3. Qed.

  Lemma fr_avail_vf : forall X (d0 : DS), dspecP (atG X d0) (@fr_avail PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold fr_avail. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma handle_at_vf : forall X (d0 : DS) i, dspecP (atG X d0) (@handle_at PState bptr zt zobj i) (VF X 0 0 0 d0).
  Proof. intros X d0 i. unfold handle_at. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma tget_vf : forall X (d0 : DS), dspecP (atG X d0) (@tget PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold tget. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma chk_enter_vf : forall X (d0 : DS), dspecP (atG X d0) (@chk_enter PState bptr zt zobj) (VF X 0 1 0 d0).
  Proof. intros X d0. unfold chk_enter. eapply resG_stG; [apply modify_G; reflexivity|]. vf_by_cases d0. Qed.

  Lemma chk_fail_vf : forall X (d0 : DS), dspecP (atG X d0) (@chk_fail PState bptr zt zobj) (VF X 0 0 1 d0).
  Proof. intros X d0. unfold chk_fail. eapply resG_stG; [apply modify_G; reflexivity|]. vf_by_cases d0. Qed.

  Lemma dsl_vnote_vf : forall X (d0 : DS) line,
    dspecP (atG X d0) (dsl_vnote ps_so set_so_ps Lz line) (VF X 1 0 0 d0).
  Proof.
    intros X d0 line. unfold dsl_vnote. eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|]. apply vnote_upd_vf; [apply Lz_line_239| apply Lz_out_max].
  Qed.

   
  Lemma if_vf : forall {A} (b : bool) (m1 m2 : MDP A) X k1 c1 f1 k2 c2 f2 (d0 : DS) P,
    dspecP P m1 (VF X k1 c1 f1 d0) -> dspecP P m2 (VF X k2 c2 f2 d0) ->
    dspecP P (if b then m1 else m2) (VF X (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
  Proof.
    intros A b m1 m2 X k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
    - eapply stG_weaken; [exact H1|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
    - eapply stG_weaken; [exact H2|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
  Qed.

  Lemma z_serD_vf : forall X (d0 : DS) kind p n,
    dspecP (atG X d0) (@z_serS PState bptr ps_so set_so_ps zser_def zser_inf zser_gz zser_fd kind p n) (VF X 0 0 0 d0).
  Proof.
    intros X d0 kind p n. unfold z_serS. destruct p as [[bs|bs|z ds|z st|g|fd]|]; try apply ret_vf.
    -  
      vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
    - vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
     
    - vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
    - vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
  Qed.

  

  Ltac vatom_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecP _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecP _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf
    | |- dspecP _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf
    | |- dspecP _ (@dsl_u64 _ _ _ _) _ => apply dsl_u64_vf
    | |- dspecP _ (@fr_avail _ _ _ _) _ => apply fr_avail_vf
    | |- dspecP _ (@handle_at _ _ _ _ _) _ => apply handle_at_vf
    | |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf
    | |- dspecP _ (@chk_enter _ _ _ _) _ => apply chk_enter_vf
    | |- dspecP _ (@chk_fail _ _ _ _) _ => apply chk_fail_vf
    | |- dspecP _ (dsl_vnote _ _ _ _) _ => apply dsl_vnote_vf
    | |- dspecP _ (@z_serS _ _ _ _ _ _ _ _ _ _ _) _ => apply z_serD_vf
    | |- dspecP _ (ret _) _ => apply ret_vf
    | |- dspecP _ (retD _) _ => apply ret_vf
    | |- dspecP _ getD _ => apply getD_vf
    | |- dspecP _ (if _ then _ else _) _ => eapply if_vf; [vchain_with self | vchain_with self]
    | |- dspecP _ (match ?x with _ => _ end) _ => destruct x; vchain_with self
    end.
  Ltac vatom := idtac; vatom_gen vatom.
  Ltac vsolve := vsolve_with vatom.

  Lemma vop_checkD_vf : forall X (d0 : DS) sub,
    dspecP (atG X d0) (vop_checkD ps_so set_so_ps TGT sub) (VF X 1 0 0 d0).
  Proof.
    intros X d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetSP zlib_targetS zlib_targetS_e dtD_limits]. vsolve.
  Qed.

  Lemma snap_slotD_vf : forall X (d0 : DS) i,
    dspecP (atG X d0) (snap_slotD ps_so set_so_ps TGT i) (VF X 1 0 0 d0).
  Proof. intros X d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetSP zlib_targetS zlib_targetS_e dtD_limits]. vsolve. Qed.

  Lemma snap_slots_vf : forall X (d0 : DS),
    dspecP (atG X d0) (mrep 16 (snap_slotD ps_so set_so_ps TGT)) (VF X 16 0 0 d0).
  Proof.
    intros X d0. eapply stG_weaken.
    - apply (mrep_stG _ X (fun j d => vf (Z.of_N j) 0 0 d0 d)); [| apply vf_refl; lia].
      intros j d Hj Vj. eapply stG_weaken; [apply snap_slotD_vf|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia. eapply vf_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatom_snap := idtac; lazymatch goal with |- dspecP _ (mrep _ _) _ => apply snap_slots_vf | |- _ => vatom_gen vatom_snap end.
  Lemma dsl_snapD_vf : forall X (d0 : DS),
    dspecP (atG X d0) (dsl_snapD ps_so set_so_ps TGT) (VF X 17 0 0 d0).
  Proof.
    intros X d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetSP zlib_targetS zlib_targetS_e].
    vsolve_with vatom_snap.
  Qed.

  Ltac vatom_vop := idtac; lazymatch goal with
                     | |- dspecP _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vf
                     | |- dspecP _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vf
                     | |- _ => vatom_gen vatom_vop end.
  Lemma dsl_vopD_vf : forall X (d0 : DS),
    dspecP (atG X d0) (dsl_vopD ps_so set_so_ps TGT) (VF X 17 1 1 d0).
  Proof.
    intros X d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetSP zlib_targetS zlib_targetS_e].
    vsolve_with vatom_vop.
  Qed.

   
  Definition stGv {A} (X : list bptr) (K : A -> DS -> Prop) : A -> dassn PState bptr zt zobj :=
    fun a d s mo => K a d /\ GI (dheld d ++ X) s mo.
  Lemma bind_stGv : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr zt zobj) (K : A -> DS -> Prop) (Q : B -> dassn PState bptr zt zobj),
    dspecP P m (stGv X K) -> (forall a d1, K a d1 -> dspecP (atG X d1) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof.
    intros A B m f X P K Q Hm Hf. eapply dspecP_bind; [exact Hm|].
    intros a d. apply mspecP_pointwise. intros s mo [HK HG].
    eapply mspecP_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HG].
  Qed.

  Lemma resG_stGv : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : A -> DS -> Prop),
    dspecP P m (resG X a1 d1) -> K a1 d1 -> dspecP P m (stGv X K).
  Proof. intros A m X P a1 d1 K Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo (-> & -> & HG). split; [exact HK| exact HG]. Qed.

  Lemma stGv_weaken : forall {A} (m : MDP A) X P (K K' : A -> DS -> Prop),
    dspecP P m (stGv X K) -> (forall a d, K a d -> K' a d) -> dspecP P m (stGv X K').
  Proof. intros A m X P K K' Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.

   
  Lemma tget_eqv : forall X (d0 : DS),
    dspecP (atG X d0) (@tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d0 /\ d' = d0)).
  Proof. intros X d0. unfold tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; reflexivity. Qed.

  

  Lemma cap_note_frame : forall (d0 : DS) line, dinv d0 -> libinv d0 -> arm_room d0 ->
    dinv (vnote_upd Lz true line d0) /\ libinv (vnote_upd Lz true line d0) /\ arm_frame d0 (vnote_upd Lz true line d0).
  Proof.
    intros d0 line Hd Hl Hr. destruct Hr as (Hpc & Hal & Hob).
    assert (Hob' : d_out_bytes d0 + 239 < 2^63) by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia).
    pose proof (zlength_note_clip Lz line) as Hn. pose proof Lz_line_239 as H239.
    assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
    pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (vw_digest _ (di_wf _ Hd))) as HF.
    assert (HL : libinv (vnote_upd Lz true line d0)).
    { eapply (li_vm _ _ _ _ _ AM); [exact Hl| ..]; unfold vnote_upd; destruct (d_terse d0); [reflexivity| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)); reflexivity..]. }
    split; [| split; [exact HL|]].
    - unfold vnote_upd. destruct Hd as [W L A H00 HBY HID]. destruct W.
      destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
      all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
    - unfold vnote_upd. clear HL Hl Hd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in Hpc, Hal, Hob, Hob', Hn, HF |- *.
      destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
        constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX;
        try reflexivity; try lia; try (exists []; reflexivity).
      all: eexists [_]; reflexivity.
  Qed.

  

   
  Lemma cap_note_t : forall (d0 : DS) line, d_t (vnote_upd Lz true line d0) = d_t d0.
  Proof.
    intros d0 line. unfold vnote_upd. destruct (d_terse d0);
      [reflexivity| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)); reflexivity].
  Qed.

   
  Lemma cap_note_h : forall (d0 : DS) line, d_h (vnote_upd Lz true line d0) = d_h d0.
  Proof.
    intros d0 line. unfold vnote_upd. destruct (d_terse d0);
      [reflexivity| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)); reflexivity].
  Qed.

  Lemma z_stepD_G : forall X (d0 : DS) k, (k < 59)%N -> dinv d0 -> libinv d0 -> arm_room d0 ->
    SysOkD.sys_ok (zt_sys (d_t d0)) -> GzModeTie.gz_mode_tie (d_h d0) ->
    (1 <= d_steps d0 /\ d_steps d0 <= GZSM /\ RUNS (d_steps d0 - 1) d0) ->
    dspecP (atG X d0) (dtD_step TGT k)
           (stGv X (fun rc d' => 0 <= rc <= 2 /\ dinv2 d' /\ arm_frame d0 d' /\ SysOkD.sys_ok (zt_sys (d_t d'))
                                 /\ GzModeTie.gz_mode_tie (d_h d') /\ RUNS (d_steps d0) d')).
  Proof.
    intros X d0 k Hk Hd Hl Hr Hw Ht HRu. cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    assert (HP : (dinv d0 /\ arm_room d0 /\ DinvLift.DPRE d0) /\ SysOkD.sys_ok (zt_sys (d_t d0)))
      by (split; [split; [exact Hd| split; [exact Hr| exact (PS_OF d0 Hd Hr Hl (SysOkD.sys_ok_wf _ Hw))]]| exact Hw]).
    assert (HPt : (dinv d0 /\ arm_room d0 /\ DinvLift.DPRE d0) /\ GzModeTie.gz_mode_tie (d_h d0))
      by (split; [exact (proj1 HP)| exact Ht]).
    destruct (N.eqb_spec k 27) as [->|NE].
    - eapply dspecP_post;
        [apply at_mspecP; eapply (runs_tall_and _ _ d0 _ _ _ (KRUN27 (d_steps d0)) (proj2 (proj2 HRu)));
         eapply (GzTieD.tie_tall_and _ _ d0 _ _ KTIE27 HPt);
         eapply (SysOkD.sysok_tall_and _ _ d0 _ _ KSW27 HP); apply H27; [exact Hd| exact Hl| exact Hr]|].
      intros rc d s mo ((((HG & H1 & H2 & H3 & H4) & H5) & H6) & H7); cbn in *. unfold stGv, dinv2. auto 10.
    - destruct (N.leb_spec 28 k) as [H28|H28].
      + eapply bind_stGv; [apply tget_eqv|]. intros t d1 [-> ->]. cbv zeta.
        destruct (Z.ltb_spec SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d0)))) as [Hc|Hc].
        * eapply (bind_stG _ _ X _ (fun d' => dinv d' /\ libinv d' /\ arm_frame d0 d' /\ SysOkD.sys_ok (zt_sys (d_t d'))
                                               /\ GzModeTie.gz_mode_tie (d_h d') /\ RUNS (d_steps d0) d')).
          -- unfold znote, dsl_note. eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|].
             match goal with |- context [vnote_upd Lz true ?l d0] => destruct (cap_note_frame d0 l Hd Hl Hr) as (N1 & N2 & N3) end.
             split; [exact N1| split; [exact N2| split; [exact N3| split; [rewrite cap_note_t; exact Hw| split; [rewrite cap_note_h; exact Ht|]]]]].
             eapply runs_h; [apply cap_note_h|]. apply (runs_mono (d_steps d0 - 1)); [lia| exact (proj2 (proj2 HRu))].
          -- intros _ d2 (D2 & L2 & F2 & W2 & T2 & R2). eapply resG_stGv; [apply ret_G|]. unfold dinv2. split; [unfold DSL_SKIP; lia|]. auto 8.
        * eapply dspecP_post;
            [apply at_mspecP; eapply (GzTieD.tie_tall_and _ _ d0 _ _ (KTIE k Hk NE) HPt);
             eapply (SysOkD.sysok_tall_and _ _ d0 _ _ (KSW k Hk NE) HP);
             apply (am_specP _ _ _ _ _ AM);
             [exact Hk| exact NE| intros _; exact Hc| intros _; exact Hw| intros _; exact Ht| exact HRu| exact Hd| exact Hl| exact Hr]|].
          intros rc d s mo (((HG & H1 & H2 & H3 & H4 & H4r) & H5) & H6); cbn in *. unfold stGv, dinv2. auto 10.
      + eapply dspecP_post;
          [apply at_mspecP; eapply (GzTieD.tie_tall_and _ _ d0 _ _ (KTIE k Hk NE) HPt);
           eapply (SysOkD.sysok_tall_and _ _ d0 _ _ (KSW k Hk NE) HP);
           apply (am_specP _ _ _ _ _ AM);
           [exact Hk| exact NE| intros H; lia| intros H; exfalso; lia| intros H; exfalso; lia| exact HRu| exact Hd| exact Hl| exact Hr]|].
        intros rc d s mo (((HG & H1 & H2 & H3 & H4 & H4r) & H5) & H6); cbn in *. unfold stGv, dinv2. auto 10.
  Qed.

  Lemma frame_hdrD_G : forall X (d0 : DS) raw p fe, hdrZ (d_prog d0) (d_pc d0) = (raw, p, fe) ->
    dspecP (atG X d0) (@frame_hdrD PState bptr zt zobj) (resG X raw (sd_fe (sd_pc (sd_op_off d0 (d_pc d0)) p) fe)).
  Proof.
    intros X d0 raw p fe E. unfold frame_hdrD. apply dspecP_pure. intros d s mo [-> HG]. rewrite E. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. exact HG.
  Qed.

   
  Lemma frame_iterD_G : forall nb X (d0 : DS), LI nb d0 -> SysOkD.sys_ok (zt_sys (d_t d0)) -> GzModeTie.gz_mode_tie (d_h d0) ->
    RUNS (d_steps d0) d0 -> loop_live d0 = true ->
    dspecP (atG X d0) (frame_iterD ps_so set_so_ps TGT)
           (stG X (fun d' => LI nb d' /\ d_budget d' = d_budget d0 + 1 /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0
                             /\ SysOkD.sys_ok (zt_sys (d_t d')) /\ GzModeTie.gz_mode_tie (d_h d') /\ RUNS (d_steps d') d')).
  Proof.
    intros nb X d0 HLI Hw Ht HRu Hlive. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
    unfold loop_live in Hlive. apply andb_prop in Hlive. destruct Hlive as [Hpc Hbud]. apply Z.ltb_lt in Hpc. apply Z.ltb_lt in Hbud.
    pose proof (vw_cur _ (di_wf _ Hd)) as Hcur.
    destruct (hdrZ (d_prog d0) (d_pc d0)) as [[raw p] fe] eqn:E.
    pose proof (dinv_hdr d0 raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
    unfold frame_iterD. eapply bind_G; [apply frame_hdrD_G; exact E|].
    set (d1 := sd_fe (sd_pc (sd_op_off d0 (d_pc d0)) p) fe) in *.
    eapply bind_G; [apply modify_G; reflexivity|].
    set (d2 := sd_budget (sd_nbits d1 0) (d_budget d1 + 1)).
    assert (Hd2 : dinv d2) by (apply dinv_bump; [exact Hd1| subst d1; cbn; lia]).
    pose proof (hdrZ_pc (d_prog d0) (d_pc d0) ltac:(lia) (vw_prog _ (di_wf _ Hd))) as Hh. rewrite E in Hh.
    destruct (Z.eqb_spec raw DSL_OP_VM) as [Er|NEr].
    -  
      eapply bind_stG; [eapply dsl_vopD_vf|]. intros u d3 V3.
      pose proof (vw_budget _ (di_wf _ Hd)) as Hbw.
      assert (Hd3 : dinv d3).
      { eapply (dinv_vf 17 1 1 d2 d3 Hd2 V3); try lia; subst d2 d1; cbn; unfold FRAME_OUT in Hob; lia. }
      assert (Hl3 : libinv d3) by (eapply libinv_vf; [| exact V3]; subst d2 d1; libvm Hl).
      pose proof (vf_t _ _ _ _ _ V3) as T3. pose proof (vf_h _ _ _ _ _ V3) as H3h. pose proof (vf_steps _ _ _ _ _ V3) as S3.
      eapply resG_stG; [apply modify_G; reflexivity|].
      assert (HRu3 : RUNS (d_steps (sd_pc d3 (d_fe d3))) (sd_pc d3 (d_fe d3))).
      { apply (runs_h _ d0); [cbn [sd_pc d_h]; rewrite H3h; subst d2 d1; reflexivity|].
        cbn [sd_pc d_steps]. rewrite S3. subst d2 d1. cbn [sd_budget sd_nbits sd_fe sd_pc sd_op_off d_steps]. exact HRu. }
      destruct V3. subst d2 d1. cbn in *.
      split; [| split; [| split; [| split; [| split; [cbn; rewrite T3; exact Hw| split; [cbn; rewrite H3h; exact Ht| exact HRu3]]]]]; cbn; congruence].
      constructor; cbn; unfold ARM_TICKS_MAX, FRAME_OUT in *; try lia; [apply dinv_pcfe; exact Hd3| libvm Hl3].
    -  
      eapply (bind_stG _ _ X _ (fun d5 => LI nb (sd_pc d5 (d_fe d5)) /\ d_budget d5 = d_budget d0 + 1 /\ d_step_max d5 = d_step_max d0 /\ d_prog d5 = d_prog d0
                                          /\ SysOkD.sys_ok (zt_sys (d_t d5)) /\ GzModeTie.gz_mode_tie (d_h d5) /\ RUNS (d_steps d5) d5)).
      + eapply bind_G; [apply modify_G; reflexivity|].
        set (d3 := sd_steps d2 (d_steps d2 + 1)).
        assert (Hd3 : dinv d3) by (apply dinv_steps; [exact Hd2| subst d2 d1; cbn; pose proof (vw_steps _ (di_wf _ Hd)); cbn in *; lia]).
        assert (Hl3 : libinv d3) by (subst d3 d2 d1; libvm Hl).
        assert (Hw3 : SysOkD.sys_ok (zt_sys (d_t d3))) by (subst d3 d2 d1; exact Hw).
        assert (Ht3 : GzModeTie.gz_mode_tie (d_h d3)) by (subst d3 d2 d1; exact Ht).
         
        assert (HS3 : d_steps d3 = d_steps d0 + 1) by (subst d3 d2 d1; reflexivity).
        assert (HRu3 : 1 <= d_steps d3 /\ d_steps d3 <= GZSM /\ RUNS (d_steps d3 - 1) d3).
        { pose proof (vw_steps _ (di_wf _ Hd)) as V0. pose proof (vw_steps _ (di_wf _ Hd3)) as V3.
          pose proof (vw_budget _ (di_wf _ Hd3)) as B3.
          assert (SM3 : d_step_max d3 = d_step_max d0) by (subst d3 d2 d1; reflexivity).
          split; [lia| split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX; lia|]].
          rewrite HS3. replace (d_steps d0 + 1 - 1) with (d_steps d0) by lia.
          apply (runs_h _ d0); [subst d3 d2 d1; reflexivity| exact HRu]. }
        cbv zeta. eapply bind_stGv.
        * eapply z_stepD_G; [| exact Hd3| exact Hl3| | exact Hw3| exact Ht3| exact HRu3].
          -- apply N.mod_lt. cbn. lia.
          -- subst d3 d2 d1. unfold arm_room. cbn. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, FRAME_OUT, NB_MAX in *. lia.
        * intros rc d4 (Hrc & [Hd4 Hl4] & AF & W4 & T4 & R4).
          assert (R4' : RUNS (d_steps d4) d4) by (rewrite (af_steps _ _ AF); exact R4). clear R4.
          rewrite accountD_eq.
          revert R4'. destruct AF. subst d3 d2 d1. cbn in *. intros R4'.
          pose proof (di_wf _ Hd) as W0. destruct W0.
          pose proof (account_frame d4 (Z.of_N (Z.to_N raw mod 59)%N) rc) as AFr. cbv zeta in AFr.
          destruct AFr as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
          assert (Hd5 : dinv (account_fun (Z.of_N (Z.to_N raw mod 59)) rc d4)) by (apply dinv_account; [exact Hd4| lia| lia| lia]).
          assert (Hl5 : libinv (account_fun (Z.of_N (Z.to_N raw mod 59)) rc d4)).
          { eapply (li_vm _ _ _ _ _ AM); [exact Hl4| | |]; unfold account_fun; destruct (norm_rc_cases rc) as [En|[En|En]]; rewrite En; reflexivity. }
          assert (T5 : d_t (account_fun (Z.of_N (Z.to_N raw mod 59)) rc d4) = d_t d4)
            by (unfold account_fun; destruct (norm_rc_cases rc) as [En|[En|En]]; rewrite En; reflexivity).
          assert (H5h : d_h (account_fun (Z.of_N (Z.to_N raw mod 59)) rc d4) = d_h d4)
            by (unfold account_fun; destruct (norm_rc_cases rc) as [En|[En|En]]; rewrite En; reflexivity).
          assert (S5h : d_steps (account_fun (Z.of_N (Z.to_N raw mod 59)) rc d4) = d_steps d4)
            by (unfold account_fun; destruct (norm_rc_cases rc) as [En|[En|En]]; rewrite En; reflexivity).
          eapply resG_stG; [apply modify_G; exact B10|].
          split; [| split; [| split; [| split; [| split; [first [rewrite T5; exact W4| cbn; rewrite T5; exact W4| congruence]
                                                          | split; [first [rewrite H5h; exact T4| cbn; rewrite H5h; exact T4| congruence]
                                                                   | rewrite S5h; apply (runs_h _ d4); [exact H5h| exact R4']]]]]];
                    rewrite ?B1, ?B2, ?B3; congruence].
          constructor; cbn; rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7; unfold ARM_TICKS_MAX, FRAME_OUT, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia;
            [apply dinv_pcfe; exact Hd5| libvm Hl5].
      + intros u d5 (K1 & K2 & K3 & K4 & K5 & K6 & K7). eapply resG_stG; [apply modify_G; reflexivity|].
        refine (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 (conj K6 _)))))).
        apply (runs_h _ d5); [reflexivity| exact K7].
  Qed.

   
  Lemma run_framesD_G : forall fuel nb X (d0 : DS), LI nb d0 -> SysOkD.sys_ok (zt_sys (d_t d0)) ->
    GzModeTie.gz_mode_tie (d_h d0) -> RUNS (d_steps d0) d0 -> Z.of_nat fuel = d_step_max d0 - d_budget d0 ->
    dspecP (atG X d0) (run_framesD ps_so set_so_ps TGT fuel)
           (stG X (fun d' => LI nb d' /\ loop_live d' = false /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0
                             /\ SysOkD.sys_ok (zt_sys (d_t d')) /\ GzModeTie.gz_mode_tie (d_h d') /\ RUNS (d_steps d') d')).
  Proof.
    induction fuel as [|f IH]; intros nb X d0 HLI Hw Ht HRu Hfuel; cbn [run_framesD].
    - eapply bind_G; [apply getD_G|]. destruct (loop_live d0) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + eapply resG_stG; [apply ret_G|].
        split; [exact HLI| split; [exact E| split; [reflexivity| split; [reflexivity| split; [exact Hw| split; [exact Ht| exact HRu]]]]]].
    - eapply bind_G; [apply getD_G|]. destruct (loop_live d0) eqn:E.
      + eapply bind_stG; [apply frame_iterD_G; [exact HLI| exact Hw| exact Ht| exact HRu| exact E]|].
        intros u d1 (L1 & B1 & S1 & P1 & W1 & T1 & R1).
        eapply stG_weaken; [apply IH; [exact L1| exact W1| exact T1| exact R1| rewrite B1, S1; lia]|].
        intros d (L2 & E2 & S2 & P2 & W2 & T2 & R2).
        split; [exact L2| split; [exact E2| split; [congruence| split; [congruence| split; [exact W2| split; [exact T2| exact R2]]]]]].
      + eapply resG_stG; [apply ret_G|].
        split; [exact HLI| split; [exact E| split; [reflexivity| split; [reflexivity| split; [exact Hw| split; [exact Ht| exact HRu]]]]]].
  Qed.

   
  Lemma dsl_unreachedD_G : forall nb X (d0 : DS), LI nb d0 -> loop_live d0 = false ->
    dspecP (atG X d0) (dsl_unreachedD ps_so set_so_ps TGT)
           (stG X (fun d' => dinv d' /\ d_alloc_n d' = d_alloc_n d0 /\ d_arena d' = d_arena d0 /\ d_blocks d' = d_blocks d0
                           /\ d_h d' = d_h d0 /\ d_t d' = d_t d0)).
  Proof.
    intros nb X d0 HLI Hdead. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. 
    unfold dsl_unreachedD. cbn [dtD_limits zlib_targetSP zlib_targetS zlib_targetS_e].
    eapply bind_G; [apply getD_G|].
    destruct (Z.leb_spec (zlength (d_prog d0)) (d_pc d0)) as [Hge|Hlt].
    - eapply resG_stG; [apply ret_G|]. split; [exact Hd| repeat split; reflexivity].
    -  
      pose proof (vw_cur _ W) as Hcur. pose proof (vw_prog _ W) as HB.
      destruct (uloop_fun_total (length (d_prog d0)) 0 d0 HB ltac:(lia) ltac:(unfold zlength; lia)) as [[n d1] E1].
      pose proof (uloop_fun_frame _ _ _ _ _ HB ltac:(lia) E1) as ([Ueq Upc Ucur] & Un & Uend).
      assert (Hc1 : 0 <= d_op_off d1 <= d_pc d1 /\ d_pc d1 <= d_fe d1 <= zlength (d_prog d0)).
      { destruct Ucur as [E|C]; [rewrite E; lia| lia]. }
      eapply bind_G.
      { intros d s mo [-> HG]. rewrite unreached_loopD_eq, E1. cbn. split; [reflexivity|]. split; [reflexivity|].
        rewrite Ueq. unfold dheld, held. cbn. exact HG. }
      destruct (Z.eqb_spec n 0) as [->|Hn].
      + eapply resG_stG; [apply ret_G|]. rewrite Ueq. cbn. split; [| repeat split; reflexivity].
        destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + set (g := fun d : DS => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
        assert (Hd2 : dinv (g d1)).
        { subst g. rewrite Ueq. pose proof (vw_prog_len _ W). pose proof (vw_budget _ W).
          destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; unfold zlength in *; try lia. }
        eapply bind_G; [apply (modify_G g); rewrite Ueq; reflexivity|].
        eapply bind_G; [apply getD_G|].
        eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|].
        match goal with |- context [vnote_upd Lz false ?l (g d1)] => pose proof (vnote_upd_vf Lz l (g d1) Lz_line_239 Lz_out_max) as V end.
        split.
        * eapply (dinv_vf 1 0 0 (g d1)); [exact Hd2| exact V| lia| lia| lia| | |];
            subst g; rewrite Ueq; cbn; pose proof (vw_prog_len _ W); pose proof (vw_budget _ W); unfold FRAME_OUT, zlength in *; lia.
        * rewrite (vf_alloc_n _ _ _ _ _ V), (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V), (vf_h _ _ _ _ _ V), (vf_t _ _ _ _ _ V).
          subst g. rewrite Ueq. cbn. repeat split; reflexivity.
  Qed.

  Lemma dsl_zalloc_stG : forall X (d0 : DS) n (K : DS -> Prop), dinv d0 ->
    (forall d', dinv d' -> (d' = d0 \/ exists p, d' = zalloc_push Lz n p d0) -> K d') ->
    dspecP (atG X d0) (dsl_zalloc raw_malloc Lz n) (stG X K).
  Proof.
    intros X d0 n K Hd HK. eapply dspecP_post; [apply dsl_zalloc_G; cbv; reflexivity|].
    intros b d s mo [(-> & Hok & -> & HG)|(-> & Hok & p & -> & HG)]; split; auto.
    - apply HK; [| right; eexists; reflexivity]. apply dinv_zalloc_push; auto.
  Qed.

  Lemma rinitD_G : forall nb X (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) ->
    ginv nb d0 -> d_arena d0 = [] ->
    dspecP (atG X d0) (rinitD TGT config payload repeats terse step_max)
           (stG X (rinit_post (d_alloc_n d0) config payload repeats terse step_max)).
  Proof.
    intros nb X d0 config payload repeats terse step_max IO Hr Hs G Har. unfold rinitD.
    eapply bind_G; [apply getD_G|].
     
    cbn [dtD_begin dtD_limits zlib_targetSP zlib_targetS zlib_targetS_e].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply dinv_fresh; eauto; eapply (SpinePure.ginv_blocks zstepD zkill_def zkill_inf zkill_gz libinv AM); eauto).
    assert (Hl1 : libinv d1) by (subst d1; eapply libinv_fresh; eauto).
    assert (HE1 : slots_empty d1) by reflexivity.
    eapply bind_G.
    { apply dspecP_put. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
      unfold dheld, held in *. rewrite Har in HG. subst d1. cbn [d_arena d_blocks fresh_dstate app map] in *. exact HG. }
    unfold z_beginS.
    set (Q := fun d : DS => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ libinv d /\ slots_empty d).
    assert (HQ1 : Q d1) by (subst Q d1; cbn [fresh_dstate d_budget d_step_max d_prog d_cfg d_repeats d_terse d_alloc_n d_out_bytes d_n_chk d_n_fail d_pc]; repeat split; try reflexivity; assumption).
    assert (QZ : forall d n p, Q d -> Q (zalloc_push Lz n p d)).
    { intros d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_zalloc_push d n p QL) | revert QE; unfold slots_empty, zalloc_push; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; unfold zalloc_push; destruct d; cbn -[Z.add Z.of_N N.add N.succ]; intros; assumption. }
    assert (QT : forall d t, Q d -> Q (sd_t d t)).
    { intros d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_empty_t d t QL QE) | revert QE; unfold slots_empty; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; destruct d; cbn; intros; assumption. }
    assert (STEP : forall (d : DS) n X', dinv d -> Q d ->
      dspecP (atG X' d) (dsl_zalloc raw_malloc Lz n) (stG X' (fun d' => dinv d' /\ Q d'))).
    { intros d n X' Hd HQ. apply dsl_zalloc_stG; auto. intros d' Hd' [->|[p ->]]; auto. }
    eapply bind_stG; [apply STEP; [exact Hd1| exact HQ1]|]. intros a d2 [Hd2 HQ2].
    eapply bind_stG; [apply STEP; [exact Hd2| exact HQ2]|]. intros b d3 [Hd3 HQ3].
    eapply bind_stG; [apply STEP; [exact Hd3| exact HQ3]|]. intros c d4 [Hd4 HQ4].
    eapply bind_stG; [apply STEP; [exact Hd4| exact HQ4]|]. intros w d5 [Hd5 HQ5].
     
    eapply bind_stGv; [apply tget_eqv|]. intros t0 d5' [-> ->].
    unfold tput. eapply resG_stG; [apply modify_G; reflexivity|].
    match goal with |- rinit_post _ _ _ _ _ _ (sd_t d5 ?t) => pose proof (QT d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    clearbody d6. subst Q. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HL6 & HE6).
    destruct G as [GL GH GS GA GNB].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.

   
  Lemma rinitD_Gw : forall nb X (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) ->
    ginv nb d0 -> SysOkD.sys_ok (zt_sys (d_t d0)) -> d_arena d0 = [] ->
    dspecP (atG X d0) (rinitD TGT config payload repeats terse step_max)
           (stG X (fun d' => rinit_post (d_alloc_n d0) config payload repeats terse step_max d' /\ SysOkD.sys_ok (zt_sys (d_t d'))
                             /\ GzModeTie.gz_mode_tie (d_h d') /\ RUNS (d_steps d') d')).
  Proof.
    intros nb X d0 config payload repeats terse step_max IO Hr Hs G Hw Har. unfold rinitD.
    eapply bind_G; [apply getD_G|].
    cbn [dtD_begin dtD_limits zlib_targetSP zlib_targetS zlib_targetS_e].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply dinv_fresh; eauto; eapply (SpinePure.ginv_blocks zstepD zkill_def zkill_inf zkill_gz libinv AM); eauto).
    assert (Hl1 : libinv d1) by (subst d1; eapply libinv_fresh; eauto).
    assert (HE1 : slots_empty d1) by reflexivity.
    assert (HW1 : SysOkD.sys_ok (zt_sys (d_t d1))) by (subst d1; exact Hw).
    eapply bind_G.
    { apply dspecP_put. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
      unfold dheld, held in *. rewrite Har in HG. subst d1. cbn [d_arena d_blocks fresh_dstate app map] in *. exact HG. }
    unfold z_beginS.
    set (Q := fun d : DS => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ libinv d /\ slots_empty d).
    assert (HQ1 : Q d1) by (subst Q d1; cbn [fresh_dstate d_budget d_step_max d_prog d_cfg d_repeats d_terse d_alloc_n d_out_bytes d_n_chk d_n_fail d_pc]; repeat split; try reflexivity; assumption).
    assert (QZ : forall d n p, Q d -> Q (zalloc_push Lz n p d)).
    { intros d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_zalloc_push d n p QL) | revert QE; unfold slots_empty, zalloc_push; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; unfold zalloc_push; destruct d; cbn -[Z.add Z.of_N N.add N.succ]; intros; assumption. }
    assert (QT : forall d t, Q d -> Q (sd_t d t)).
    { intros d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_empty_t d t QL QE) | revert QE; unfold slots_empty; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; destruct d; cbn; intros; assumption. }
    assert (STEP : forall (d : DS) n X', dinv d -> Q d ->
      dspecP (atG X' d) (dsl_zalloc raw_malloc Lz n) (stG X' (fun d' => (dinv d' /\ Q d') /\ d_t d' = d_t d))).
    { intros d n X' Hd HQ. apply dsl_zalloc_stG; [exact Hd|]. intros d' Hd' [->|[p ->]].
      - split; [split; assumption| reflexivity].
      - split; [split; [assumption| apply QZ; exact HQ]| first [reflexivity| unfold zalloc_push; destruct d; reflexivity]]. }
    eapply bind_stG; [apply STEP; [exact Hd1| exact HQ1]|]. intros a d2 [[Hd2 HQ2] T2].
    eapply bind_stG; [apply STEP; [exact Hd2| exact HQ2]|]. intros b d3 [[Hd3 HQ3] T3].
    eapply bind_stG; [apply STEP; [exact Hd3| exact HQ3]|]. intros c d4 [[Hd4 HQ4] T4].
    eapply bind_stG; [apply STEP; [exact Hd4| exact HQ4]|]. intros w d5 [[Hd5 HQ5] T5].
    assert (HW5 : SysOkD.sys_ok (zt_sys (d_t d5))) by (rewrite T5, T4, T3, T2; exact HW1).
     
    assert (Ht5 : GzModeTie.gz_mode_tie (d_h d5)).
    { clear - HQ5. subst Q. destruct HQ5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE5).
      unfold slots_empty in HE5. rewrite HE5. apply GzTieD.tie_empty_slots. }
     
    assert (Hu5 : forall s, RUNS s d5).
    { intros s. apply runs_empty. subst Q. destruct HQ5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE5). exact HE5. }
    eapply bind_stGv; [apply tget_eqv|]. intros t0 d5' [-> ->].
    unfold tput. eapply resG_stG; [apply modify_G; reflexivity|].
    match goal with |- context [sd_t d5 ?t] =>
      assert (Hw6 : SysOkD.sys_ok (zt_sys t))
        by (exact (SysOkD.sysok_reset _ HW5)) end.
    split; [| split; [exact Hw6| split; [exact Ht5| apply (runs_h _ d5); [reflexivity| apply Hu5]]]].
    match goal with |- rinit_post _ _ _ _ _ _ (sd_t d5 ?t) => pose proof (QT d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    clearbody d6. subst Q. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HL6 & HE6).
    destruct G as [GL GH GS GA GNB].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.

  Lemma summaryD_G : forall X (d0 : DS) rep,
    dspecP (fun d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo)
           (summaryD ps_so set_so_ps TGT rep) (resG X tt (summary_state rep d0)).
  Proof.
    intros X d0 rep. unfold summaryD. eapply bind_G; [apply summary_clear_G|].
    eapply bind_G; [apply getD_G|]. unfold emit_raw.
    eapply bind_G; [apply modify_G; reflexivity|].
    eapply conseq_G; [apply emitD_G; apply zlength_summary_lineD| reflexivity| reflexivity].
  Qed.

  Lemma rbodyD_G : forall nb X (d0 : DS) config payload repeats terse step_max rep,
    rinit_post nb config payload repeats terse step_max d0 -> SysOkD.sys_ok (zt_sys (d_t d0)) -> GzModeTie.gz_mode_tie (d_h d0) ->
    RUNS (d_steps d0) d0 ->
    dspecP (atG X d0) (rbodyD raw_free ps_so set_so_ps TGT rep)
           (stGv X (fun _ d' => rbody_post nb d' /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    intros nb X d0 config payload repeats terse step_max rep (HLI & HB & HS & HP & HC & HR & HT & HLL) Hw Ht HRu. unfold rbodyD.
    pose proof (di_wf _ (li_dinv _ _ _ HLI)) as W. pose proof (vw_budget _ W) as Hbud.
    eapply bind_G; [apply getD_G|].
    eapply bind_stG; [apply (run_framesD_G _ nb); [exact HLI| exact Hw| exact Ht| exact HRu| rewrite Z2Nat.id; lia]|].
    intros u1 d1 (L1 & E1 & S1 & P1 & Wsw1 & _ & _).
    eapply bind_stG; [apply (dsl_unreachedD_G nb); [exact L1| exact E1]|]. intros u2 d2 (Hd2 & A2 & Ar2 & B2 & Hh2 & T2).
    assert (Hl2 : libinv d2) by (eapply (li_vm _ _ _ _ _ AM); [exact (li_lib _ _ _ L1)| exact Hh2| exact T2| exact B2]).
    assert (Wsw2 : SysOkD.sys_ok (zt_sys (d_t d2))) by (rewrite T2; exact Wsw1).
    pose proof (li_alloc_n _ _ _ L1) as HA1. pose proof (li_step_max _ _ _ L1) as HSM1.
    pose proof (vw_budget _ (di_wf _ (li_dinv _ _ _ L1))) as HB1. pose proof (li_nb _ _ _ L1) as HN1.
    eapply bind_stG; [apply teardownD_Gw; [split; [exact Hd2| exact Hl2]| rewrite A2; unfold TD_TICKS_S, ARM_TICKS_MAX, NB_MAX in *; lia| exact Wsw2]|].
    intros u3 d3 (([Hd3 Hl3] & (A3 & Ar3 & T3) & HE3) & Wsw3).
    cbn [dtD_end zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_endS.
     
    pose proof (libinv_empty_t d3 (zt_end (d_t d3)) Hl3 HE3) as Hl4.
    eapply (bind_stG _ _ X _ (fun d => d = sd_t d3 (zt_end (d_t d3)))).
    { eapply bind_stGv; [apply tget_eqv|]. intros t0 d3' [-> ->]. unfold tput.
      eapply resG_stG; [apply modify_G; reflexivity| reflexivity]. }
    intros _ d4 ->.
    eapply dspecP_bind; [apply arena_releaseD_G|]. intros []. cbv beta.
    eapply bind_G; [apply summaryD_G|].
    eapply bind_G; [apply getD_G|].
    eapply resG_stGv; [apply ret_G|].
     
    unfold rbody_post, summary_state. cbn -[Z.add Z.mul summary_lineD ARM_TICKS_MAX].
    split; [| exact (SysOkD.spine_sysok_end _ Wsw3)].
    split; [| split; [| split; [exact HE3| split; [reflexivity|]]]].
    - destruct Hd3 as [W3 L3 A3' H003]. destruct W3; constructor; [constructor| | | | |]; cbn -[Z.add Z.mul Z.pow summary_lineD]; try assumption; try lia.
      constructor.
    - revert Hl4. destruct d3; cbn. intros Hl4. libvm Hl4.
    - unfold ARM_TICKS_MAX, TD_TICKS_S in *. rewrite A2 in A3. lia.
  Qed.

  Lemma run_repeatsD_G : forall k nb X (d0 : DS) rep config payload repeats terse step_max status any_failed,
    inputs_ok config payload -> 1 <= repeats <= 4 -> step_max_ok step_max ->
    ginv nb d0 -> SysOkD.sys_ok (zt_sys (d_t d0)) -> d_arena d0 = [] -> nb + (2^22 + TD_TICKS_S) * Z.of_nat k + 2^23 <= NB_MAX ->
    dspecP (atG X d0) (run_repeatsD raw_free ps_so set_so_ps TGT k rep config payload repeats terse step_max status any_failed)
           (stGv X (fun _ d' => (exists nb', ginv nb' d' /\ d_arena d' = []) /\ SysOkD.sys_ok (zt_sys (d_t d')))).
  Proof.
    induction k as [|k IH]; intros nb X d0 rep config payload repeats terse step_max status any_failed IO Hr Hs G Hw Har Hroom; cbn [run_repeatsD].
    - eapply resG_stGv; [apply ret_G|]. split; [exists nb; auto| exact Hw].
    - eapply bind_stG; [apply (rinitD_Gw nb); try assumption|]. intros u1 d1 (R1 & Wsw1 & Tie1 & Ru1).
      eapply bind_stGv; [eapply rbodyD_G; [exact R1| exact Wsw1| exact Tie1| exact Ru1]|]. intros [failed saw] d2 ((Hd2 & Hl2 & HE2 & Har2 & HA2) & Wsw2).
      pose proof (di_wf _ Hd2) as W2.
      apply (IH (nb + (2^22 + TD_TICKS_S))); try assumption.
      + destruct G as [GL GH GS GA GNB]. constructor.
        * exact Hl2.
        * exact HE2.
        * exact (vw_sched32 _ W2).
        * pose proof (vw_alloc_n _ W2). rewrite ARM_TICKS_rep in HA2. unfold TD_TICKS_S in *. lia.
        * unfold NB_MAX, TD_TICKS_S in *. lia.
      + unfold TD_TICKS_S in *. lia.
  Qed.

  Theorem target_runD_specP : forall X bitmap config payload,
    inputs_ok config payload -> 0 <= bitmap < 2^32 ->
    mspecP (GI X) (target_runD raw_free ps_so set_so_ps TGT bitmap config payload)
           (fun r s mo => exists J, GI (J ++ X) s mo).
  Proof.
    intros X bitmap config payload IO Hbm. unfold target_runD.
    set (c0 := nth 0 config 0). set (repeats := 1 + c0 mod 4).
    set (step_max := Z.shiftl _ _). set (d0 := init_dstate _ _ _ _).
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm.
    assert (G0 : ginv 0 d0).
    { subst d0. unfold init_dstate. constructor; cbn; [| reflexivity| lia| lia| unfold NB_MAX; lia].
      apply (li_init _ _ _ _ _ AM); cbn; [| reflexivity].
      rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. }
    assert (W0 : SysOkD.sys_ok (zt_sys (d_t d0))).
    { subst d0. first [exact (SysOkD.spine_sysok_init 0)| exact (SysOkD.spine_sysok_init _)]. }
    eapply mspecP_bind.
    - eapply mspecP_pre.
      + exact (run_repeatsD_G (Z.to_nat repeats) 0 X d0 0 config payload repeats (Z.testbit c0 2) step_max 0 false
                 IO ltac:(subst repeats; lia) (step_max_of_scale c0) G0 W0 eq_refl ltac:(subst repeats; unfold NB_MAX, TD_TICKS_S; rewrite Z2Nat.id; lia) d0).
      + intros s mo HG. split; [reflexivity|]. subst d0. unfold dheld, held, init_dstate. cbn. exact HG.
    - intros [st d'] . cbn [fst snd]. apply mspecP_ret. intros s mo [[[nb' [G' Har']] Wd'] HG].
      exists (dheld d'). exact HG.
  Qed.

End SpineP.
