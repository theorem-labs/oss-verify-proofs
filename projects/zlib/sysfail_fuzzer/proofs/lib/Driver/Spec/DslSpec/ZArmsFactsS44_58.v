(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitP ArmKitL ZArmsFactsP ZArmsFactsL GzModeTie.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure SpineFactsP LiveD SpineFactsL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunNoWf GzRunFacts GzWrite_m GzWriteRun GzWritePf
  GzWriteRunPf GzCompRunPf GzWriteTotPf GzWriteTotWPf GzPut_m GzPutRun GzPutRunPf GzRunBig GzRunBigPf StrError GzErrorS
  GzErrorRun GzFlushM GzCloseM GzCloseRunS GzqS GzqM GzqRun GzReadFacts GzSeekM GzReadM
  GzWriteHaveKeep GzWriteHaveKeepPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftSFacts ZLiftSFactsP ZKillGzFacts ZKillGzFactsP ZKillGzFactsQ
  DinvKeepD DinvKeepGz ZArmsGen BudKeepD BudKeepA DinvKeepS DinvKeepZ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS GzPutDinvS ArmsGzqS ArmsGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsWalkS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsAllD GzRunsKeepD EaBndD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDirectRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfRun GzPrintf_m GzPrintfRunPf GzPrintfBig.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).


 
 
 
Lemma wk_nitems : forall n size, 0 <= n -> 0 <= size ->
  0 <= (if size =? 0 then n else n / size) <= n /\ size * (if size =? 0 then n else n / size) <= n.
Proof.
  intros n size Hn Hs. destruct (Z.eqb_spec size 0) as [E|E]; [rewrite E; lia|].
  split; [split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]| apply Z.mul_div_le; lia].
Qed.


 
Lemma wk_rhinv_clr : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzStateS.gz_set_past 0 (GzStateS.gz_set_eof 0 g)).
Proof.
  intros g (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj (or_introl eq_refl)
          (conj (or_introl eq_refl) (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma wk_OI_clearerr : forall g, OIdef.OI_D (ZO_gz g) -> OIdef.OI_D (ZO_gz (GzqS.gz_clearerr_m g)).
Proof.
  intros g H. unfold GzqS.gz_clearerr_m. destruct (GzqS.gz_valid g); [| exact H].
  apply OIdef.OI_D_gz in H as (ND & M & _).
  change (GzStateS.gz_error_m (GzqS.gz_clearerr_eof g) Z_OK None None)
    with (GzStateS.gz_set_errmsg Z_OK GzStateS.GzNoMsg (GzqS.gz_clearerr_eof g)).
  apply OIdef.OI_D_gz. split; [| split; [| intros _; reflexivity]].
  - eapply Permutation_NoDup; [symmetry; apply GzErrorRun.blks_errmsg|]. cbn [GzErrorRun.msgblk app].
    assert (Hn : GzErrorRun.gz_blks_nomsg (GzqS.gz_clearerr_eof g) = GzErrorRun.gz_blks_nomsg g)
      by (unfold GzqS.gz_clearerr_eof; destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); reflexivity).
    rewrite Hn. apply (wk_nodup_app_r (GzErrorRun.msgblk (GzStateS.gz_msg g))).
    exact (Permutation_NoDup (GzErrorRun.gz_blks_msg g) ND).
  - destruct M as [(Mr & Rh & Wq & Ui & Wb)|(Mw & Wk)].
    + left. assert (E : GzqS.gz_clearerr_eof g = GzStateS.gz_set_past 0 (GzStateS.gz_set_eof 0 g))
        by (unfold GzqS.gz_clearerr_eof; rewrite Mr; reflexivity).
      rewrite E. split; [exact Mr|].
      split; [apply GzReadFacts.rhinv_errmsg; [apply wk_rhinv_clr; exact Rh| left; reflexivity]|].
      split; [exact Wq|]. split; [exact Ui| first [exact Wb| split; [exact (proj1 Wb)| intros _; reflexivity]]].
    + right. assert (E : GzqS.gz_clearerr_eof g = g) by (unfold GzqS.gz_clearerr_eof; rewrite Mw; reflexivity).
      rewrite E. split; [exact Mw|]. first [exact (GzErrorRun.gz_error_m_wokw g Z_OK None None Wk)| split; [exact (GzErrorRun.gz_error_m_wokw g Z_OK None None (proj1 Wk))| exact (proj2 Wk)]].
Qed.

 
 
 
 
Lemma gzoffset_lseek_run_nowf : forall g, GzRunNoWf.gz_runS_nowf 0 0 ZHooksD.G0
  (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
  [] (fun _ _ => True).
Proof.
  intros g. apply GzRunNoWf.gz_runS_of_runL_nowf.
  apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1)
           (fun o _ => ZIface.sret (GzqS.gzoffset_m g o)) [] (fun _ kept => kept = [])).
  - apply (GzRunNoWf.gz_runL_sys_step_nowf ZHooksD.G0 (fun s e => SysState.sys_lseek s e (GzStateS.gz_fd g) 0 1) []
             (fun _ kept => kept = [])).
    intros _. reflexivity.
  - intros o kept ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| exact I].
Qed.

 
 
 
Lemma wk_blks_reset : forall g, Permutation (GzStateS.gz_blks (GzStateS.gz_reset_m g)) (GzErrorRun.gz_blks_nomsg g).
Proof. intros g. exact (GzErrorRun.gz_blks_msg (GzStateS.gz_reset_m g)). Qed.

Lemma wk_OI_reset : forall g, GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.OI_D (ZO_gz g) ->
  OIdef.OI_D (ZO_gz (GzStateS.gz_reset_m g)).
Proof.
  intros g Mr H. apply OIdef.OI_D_gz in H as (ND & M & _). apply OIdef.OI_D_gz.
  split; [| split; [| intros _; reflexivity]].
  - eapply Permutation_NoDup; [symmetry; apply wk_blks_reset|].
    apply (wk_nodup_app_r (GzErrorRun.msgblk (GzStateS.gz_msg g))). exact (Permutation_NoDup (GzErrorRun.gz_blks_msg g) ND).
  - destruct M as [(_ & Rh & Wq & Ui & Wb)|(Mw & _)].
    + left. split; [exact Mr|]. split; [exact (GzSeekM.gz_rhinv_reset_m g Rh)|]. split; [exact Wq|]. split; [exact Ui| first [exact Wb| split; [exact (proj1 Wb)| intros _; reflexivity]| split; [exact (proj1 Wb)| split; [intros _; reflexivity| intros _; split; [cbn; rewrite Mr, Z.eqb_refl; reflexivity| reflexivity]]]]].
    + exfalso. rewrite Mr in Mw. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mw. lia.
Qed.

Lemma gzrewind_run_nowf : forall g, OIdef.OI_D (ZO_gz g) ->
  GzRunNoWf.gz_runS_nowf 0 0 ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) (GzStateS.gz_blks g)
    (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))).
Proof.
  intros g HOI. apply GzRunNoWf.gz_runS_of_runL_nowf.
  pose proof (proj1 (OIdef.OI_D_gz g) HOI) as (ND & _ & Hmem).
  unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g) eqn:Eok; cbv beta iota.
  - assert (Mr : GzStateS.gz_mode g = GzStateS.GZ_READ).
    { unfold GzSeekM.gzrewind_ok in Eok. apply andb_prop in Eok as [E _]. apply Z.eqb_eq in E. exact E. }
    apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0
             (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET)
             (fun r hk => if r =? -1 then ZIface.sret (-1, g)
                          else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (0, GzStateS.gz_reset_m g)))
             (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
    + apply (GzRunNoWf.gz_runL_sys_step_nowf ZHooksD.G0
               (fun s e => SysState.sys_lseek s e (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET)
               (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
      intros _. reflexivity.
    + intros r kept ->. destruct (r =? -1).
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [apply Permutation_refl| exact HOI].
      * apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g)
                 (fun _ _ => ZIface.sret (0, GzStateS.gz_reset_m g))
                 (GzStateS.gz_blks g) (fun _ kept => Permutation (GzStateS.gz_blks (GzStateS.gz_reset_m g)) kept)).
        -- unfold GzErrorS.gz_msg_free_h. destruct (GzStateS.gz_msg_freed g) as [b|] eqn:Ef.
           ++ assert (Em : exists s, GzStateS.gz_msg g = GzStateS.GzMsg b s).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s]; [intros Ef; discriminate Ef|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR); intros Ef; [discriminate Ef|]. injection Ef as <-. exists s. reflexivity. }
              destruct Em as [s Em].
              pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite Em in HM. cbn [GzErrorRun.msgblk app] in HM.
              assert (Hb : In b (GzStateS.gz_blks g)) by (apply (Permutation_in _ (Permutation_sym HM)); left; reflexivity).
              apply GzRunNoWf.gz_runL_free_nowf; [exact Hb|].
              etransitivity; [apply wk_blks_reset|]. symmetry. apply (Permutation_cons_inv (a := b)).
              etransitivity; [symmetry; apply (ZKillGzFactsQ.gz_rem1_perm b _ Hb)| exact HM].
           ++ apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
              assert (En : GzStateS.gz_msg g = GzStateS.GzNoMsg).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s] eqn:Em; [intros _; reflexivity|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR) eqn:EE; intros Ef; [| discriminate Ef].
                apply Z.eqb_eq in EE. pose proof (Hmem EE) as HN. congruence. }
              etransitivity; [apply wk_blks_reset|]. pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite En in HM.
              cbn [GzErrorRun.msgblk app] in HM. symmetry. exact HM.
        -- intros [] kept Hk. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
           split; [exact Hk| apply wk_OI_reset; [exact Mr| exact HOI]].
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [apply Permutation_refl| exact HOI].
Qed.


Lemma gzflush_runL_w : forall g fl, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunFacts.gz_runL 16 16 ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl) (GzStateS.gz_blks g)
    (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept /\ ((GzWriteRun.gz_wokw (snd r) /\ GzStateS.gz_mode g = GzStateS.GZ_WRITE) \/ snd r = g)).
Proof.
  intros g fl HW. unfold GzFlushM.gzflush_m.
  assert (WR : forall g0 a k k', Permutation k k' -> GzWriteRun.wrel g0 a k -> GzWriteRun.wrel g0 a k').
  { intros g0 a k k' Pk (Wa & Pa & Sa). split; [exact Wa| split; [eapply perm_trans; [exact Pa| exact Pk]| exact Sa]]. }
  assert (CP : forall g2 fl2 kept, GzWriteRun.gz_wokw g2 -> 0 <= fl2 <= 5 -> Permutation (GzStateS.gz_blks g2) kept ->
            GzRunFacts.gz_runL 8 8 ZHooksD.G0
              (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 fl2) kept (GzWriteRun.wrel g2)).
  { intros g2 fl2 kept W2 HF2 P2.
    eapply GzRunFacts.gz_runL_perm; [exact P2| intros a k k' Pk H; exact (WR g2 a k k' Pk H)| exact (GzCompRunPf.gz_comp_run_L g2 fl2 W2 HF2)]. }
  match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:B end.
  - apply GzRunFacts.gz_runL_ret; [lia| lia| split; [apply Permutation_refl| right; reflexivity]].
  - assert (HM : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
    { apply Bool.orb_false_iff in B as [B _]. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. exact B. }
    pose proof (HW HM) as W0.
    eapply (GzRunFacts.gz_runL_weaken (0 + 16) (0 + 16) 16 16); [lia| lia| intros a k Hk; exact Hk|].
    eapply (GzRunFacts.gz_runL_bind 0 0 16 16); [lia| apply GzErrorRun.gz_error_none_runL; [exact (proj1 (proj2 W0))| apply Permutation_refl]|].
    intros g1 kept1 [P1 E1]. cbv beta.
    assert (W1 : GzWriteRun.gz_wokw g1) by (rewrite E1; apply GzErrorRun.gz_error_m_wokw; exact W0).
    match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:F end.
    + apply GzRunFacts.gz_runL_ret; [lia| lia| split; [exact P1| left; split; [exact W1| exact HM]]].
    + assert (HF : 0 <= fl <= 5).
      { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
        unfold GzWrite_m.ZW_FINISH in F2. lia. }
      destruct (GzStateS.gz_skip g1 =? 0) eqn:SK.
      * eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8) 16 16); [lia| lia| intros a k Hk; exact Hk|].
        eapply (GzRunFacts.gz_runL_bind 0 0 8 8); [lia|
          apply GzRunFacts.gz_runL_ret with (R := fun p kept => p = (0, g1) /\ Permutation (GzStateS.gz_blks g1) kept);
            [lia| lia| split; [reflexivity| exact P1]]|].
        intros p kept2 [-> P2]. cbv beta iota. cbn [negb andb].
        eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
        eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g1 fl kept2 W1 HF P2)|].
        intros [r3 g3] kept3 (W3 & P3 & _). cbv beta iota.
        apply GzRunFacts.gz_runL_ret; [lia| lia| split; [exact P3| left; split; [exact W3| exact HM]]].
      * assert (HS : 0 < GzStateS.gz_skip g1).
        { destruct W1 as [Wk _]. unfold GzWrite_m.gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
          apply Z.eqb_neq in SK. lia. }
        eapply (GzRunFacts.gz_runLd_bind (fun r => if GzStateS.gz_size (snd r) =? 0 then 7 else 8) (fun _ => 8) 8 8 16);
          [lia| intros a; cbv beta; destruct (GzStateS.gz_size (snd a) =? 0); lia|
           eapply GzRunFacts.gz_runLd_perm; [exact P1| intros a k k' Pk Hk; exact (WR g1 a k k' Pk Hk)| exact (GzCompRunPf.gz_zero_run_fine g1 W1 HS)]|].
        intros [r g2] kept2 (W2 & P2 & _). cbv beta iota. cbn [negb andb].
        destruct (r =? -1).
        -- apply GzRunFacts.gz_runL_ret; [lia| lia| split; [exact P2| left; split; [exact W2| exact HM]]].
        -- eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
           eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g2 fl kept2 W2 HF P2)|].
           intros [r3 g3] kept3 (W3 & P3 & _). cbv beta iota.
           apply GzRunFacts.gz_runL_ret; [lia| lia| split; [exact P3| left; split; [exact W3| exact HM]]].
Qed.

 
Lemma gzflush_big : forall g fl, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunBig.gz_big_run g (fun hk => GzFlushM.gzflush_m hk g fl).
Proof.
  intros g fl WK. apply (GzRunBigPf.big_run_of_bigL g _ (GzRunBigPf.kb g) (fun _ => True)); [unfold GzRunBigPf.kb; lia|].
  unfold GzFlushM.gzflush_m. destruct (_ || _) eqn:EG; [apply GzRunBigPf.bigL_ret; exact I|].
  assert (MW : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
  { apply Bool.orb_false_iff in EG as [EG _]. apply Bool.negb_false_iff in EG. apply Z.eqb_eq in EG. exact EG. }
  destruct (GzRunBigPf.wokw_facts g (WK MW)) as [W2 PB]. rewrite <- (Nat.add_0_l (GzRunBigPf.kb g)).
  apply (GzRunBigPf.bigL_bind 0 (GzRunBigPf.kb g) _ _ (fun g1 => GzRunBigPf.gsame g g1)); [apply GzRunBigPf.gzerr_ok_none; exact PB|].
  intros g1 S1. cbv beta.
  assert (KB : GzRunBigPf.kb g1 = GzRunBigPf.kb g)
    by (unfold GzRunBigPf.kb; destruct S1 as (_ & Bs & _); rewrite Bs; reflexivity). rewrite <- KB.
  assert (W1 : 2 <= GzStateS.gz_want g1) by (destruct S1 as (_ & _ & C); rewrite C; exact W2).
  assert (PB1 : GzRunBigPf.pbound g1) by exact (GzRunBigPf.pbound_same _ _ S1 PB).
  destruct ((fl <? 0) || (GzWrite_m.ZW_FINISH <? fl)); [apply GzRunBigPf.bigL_ret; exact I|].
  destruct (GzStateS.gz_skip g1 =? 0) eqn:SK.
  - rewrite <- (Nat.add_0_l (GzRunBigPf.kb g1)).
    apply (GzRunBigPf.bigL_bind 0 (GzRunBigPf.kb g1) _ _ (fun rg => rg = (0, g1))); [apply GzRunBigPf.bigL_ret; reflexivity|].
    intros rg E; subst rg. cbv beta iota. cbn [negb andb].
    rewrite <- (Nat.add_0_r (GzRunBigPf.kb g1)).
    apply (GzRunBigPf.bigL_bind (GzRunBigPf.kb g1) 0 _ _ (fun _ => True)).
    + eapply GzRunBigPf.bigL_weaken; [| | apply GzRunBigPf.big_comp_m; assumption]; [lia| intros; exact I].
    + intros [r3 g3] _. apply GzRunBigPf.bigL_ret. exact I.
  - rewrite <- (Nat.add_0_r (GzRunBigPf.kb g1)).
    apply (GzRunBigPf.bigL_bind (GzRunBigPf.kb g1) 0 _ _ (fun rg => GzRunBigPf.comp_post g1 (snd rg) (fst rg)));
      [apply GzRunBigPf.big_zero; assumption|].
    intros [r g2] P2. cbn [fst snd] in P2. cbv beta iota. cbn [negb andb].
    destruct (r =? -1) eqn:ER; [apply GzRunBigPf.bigL_ret; exact I|].
    apply Z.eqb_neq in ER. destruct (GzRunBigPf.comp_post_ok _ _ _ P2 ER) as [P2' N2].
    assert (W2' : 2 <= GzStateS.gz_want g2) by (destruct P2 as (_ & Bw & _); rewrite Bw; exact W1).
    assert (PB2 : GzRunBigPf.pbound g2) by (unfold GzRunBigPf.pbound; destruct P2 as (A & _); rewrite A; exact PB1).
    apply (GzRunBigPf.bigL_bind0 _ _ (fun _ => True)).
    + eapply GzRunBigPf.bigL_weaken; [| | apply GzRunBigPf.big_comp_m0; assumption]; [lia| intros; exact I].
    + intros [r3 g3] _. apply GzRunBigPf.bigL_ret. exact I.
Qed.



Lemma put_fwrite_run : GzPutRun.gzfwrite_run_stmt.
Proof.
  apply GzPutRunPf.gzfwrite_run; first [exact GzCompRunPf.gz_zero_run_fine_pb| exact GzWritePf.gz_write_run_pb|
    exact GzWriteRunPf.gz_write_lfr| exact GzWriteTotPf.gz_zero_tot| exact GzWriteTotWPf.gz_write_tot].
Qed.
Lemma put_putc_run : GzPutRun.gzputc_run_stmt.
Proof.
  apply GzPutRunPf.gzputc_run; first [exact GzCompRunPf.gz_zero_run_fine_pb| exact GzWritePf.gz_write_run_pb|
    exact GzWriteRunPf.gz_write_lfr| exact GzWriteTotPf.gz_zero_tot| exact GzWriteTotWPf.gz_write_tot].
Qed.
Lemma put_puts_run : GzPutRun.gzputs_run_stmt.
Proof.
  apply GzPutRunPf.gzputs_run; first [exact GzCompRunPf.gz_zero_run_fine_pb| exact GzWritePf.gz_write_run_pb|
    exact GzWriteRunPf.gz_write_lfr| exact GzWriteTotPf.gz_zero_tot| exact GzWriteTotWPf.gz_write_tot].
Qed.

 
 
 
Ltac pw_lia50 := change (2 ^ 64) with 18446744073709551616 in *; change (2 ^ 63) with 9223372036854775808 in *;
                 change (2 ^ 62) with 4611686018427387904 in *; lia.

 
Lemma tail_keep_ru : forall g pos g', g' = snd (GzSeekM.gz_seek_tail g pos) ->
  GzStateS.gz_blks g' = GzStateS.gz_blks g /\ GzStateS.gz_strm g' = GzStateS.gz_strm g /\ GzStateS.gz_in g' = GzStateS.gz_in g
  /\ GzStateS.gz_how g' = GzStateS.gz_how g /\ GzStateS.gz_size g' = GzStateS.gz_size g /\ GzStateS.gz_again g' = GzStateS.gz_again g
  /\ GzStateS.gz_err g' = GzStateS.gz_err g /\ GzStateS.gz_msg g' = GzStateS.gz_msg g /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
  /\ GzStateS.gz_avail_in g' = GzStateS.gz_avail_in g
  /\ (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g' = GzStateS.gz_have g).
Proof.
  intros g pos g' ->. unfold GzSeekM.gz_seek_tail. cbv zeta.
  destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [Mr|Mr]; cbn [snd];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
    intros Mw; [| reflexivity].
  exfalso. rewrite Mr in Mw. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mw. lia.
Qed.

 
Lemma wk_OI_seek_tail_ru : forall g pos, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_pos g <= pos -> pos - GzStateS.gz_pos g <= GzSeekM.GZ_OFF_MAX ->
  OIdef.OI_D (ZO_gz (snd (GzSeekM.gz_seek_tail g pos))).
Proof.
  intros g pos H Hle Hmax.
  destruct (tail_keep_ru g pos _ eq_refl) as (Eb & Es & Ei & Eh & Esz & Ea & Ee & Em & Emo & Eav & Ehw).
  apply OIdef.OI_D_gz in H as (ND & M & Hm). apply OIdef.OI_D_gz.
  split; [rewrite Eb; exact ND|]. split; [| rewrite Ee, Em; exact Hm].
  destruct M as [(Mr & Rh & Wq & Ui & Wb & Cp & Sz)|(Mw & Ww & Hh)].
  - left. split; [rewrite Emo; exact Mr|]. split; [exact (GzSeekM.gz_rhinv_seek_tail g pos Rh Hle Hmax)|].
    unfold OIdef.WQ, OIdef.GzUI, OIdef.GzWB, OIdef.GzCP0 in *. rewrite Es, Ei, Eh, Eav, Esz, Ea.
    split; [exact Wq|]. split; [exact Ui|]. split; [exact Wb|]. split; [exact Cp| exact Sz].
  - right. split; [rewrite Emo; exact Mw|]. split; [exact (GzSeekM.gz_wokw_seek_tail g pos Mw Ww Hle Hmax)|].
    rewrite (Ehw Mw). exact Hh.
Qed.

 
Lemma wk_blks_copy_ru : forall g pos, Permutation (GzStateS.gz_blks (GzSeekM.gz_seek_copy g pos)) (GzErrorRun.gz_blks_nomsg g).
Proof. intros g pos. exact (GzErrorRun.gz_blks_msg (GzSeekM.gz_seek_copy g pos)). Qed.

Lemma wk_OI_seek_copy_ru : forall g pos, GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.OI_D (ZO_gz g) ->
  OIdef.OI_D (ZO_gz (GzSeekM.gz_seek_copy g pos)).
Proof.
  intros g pos Mr H. apply OIdef.OI_D_gz in H as (ND & M & _). apply OIdef.OI_D_gz.
  split; [| split; [| intros _; reflexivity]].
  - eapply Permutation_NoDup; [symmetry; apply wk_blks_copy_ru|].
    apply (wk_nodup_app_r (GzErrorRun.msgblk (GzStateS.gz_msg g))). exact (Permutation_NoDup (GzErrorRun.gz_blks_msg g) ND).
  - destruct M as [(_ & Rh & Wq & Ui & Wb & Cp & Sz)|(Mw & _)].
    + left. split; [exact Mr|]. split; [exact (GzSeekM.gz_rhinv_seek_copy g pos Rh)|].
      split; [exact Wq|]. split; [exact Ui|]. split; [exact Wb|]. split; [intros _; reflexivity| exact Sz].
    + exfalso. rewrite Mr in Mw. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mw. lia.
Qed.

 
Lemma have_rng_ru : forall g, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> 0 <= GzStateS.gz_have g <= 2 ^ 62.
Proof.
  intros g H Mr. apply OIdef.OI_D_gz in H as (_ & [(_ & Rh & _)|(Mw & _)] & _).
  - unfold GzReadM.gz_rhinv in Rh.
    destruct Rh as (_ & _ & _ & H4 & H5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H15 & _).
    destruct (Z.ltb_spec 0 (GzStateS.gz_have g)) as [Hp|Hp]; [destruct (H5 Hp); pw_lia50| pw_lia50].
  - exfalso. rewrite Mr in Mw. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mw. lia.
Qed.

 
Lemma plan_tail_ru : forall g off wh pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail pos ->
  GzStateS.gz_pos g <= pos /\ pos - GzStateS.gz_pos g <= GzSeekM.GZ_OFF_MAX.
Proof.
  intros g off wh pos. unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|]. destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  match goal with |- context [if wh =? SysState.SEEK_SET then 0 else ?e] =>
    generalize (if wh =? SysState.SEEK_SET then 0 else e); intros p0 end.
  destruct ((0 <? p0) && (GzSeekM.GZ_OFF_MAX - p0 <? off)); [intros Hc; discriminate Hc|].
  destruct (off <? SysState.s64 (- p0)); [intros Hc; discriminate Hc|].
  pose proof (GzRunsKeepD.s64_range_ru (p0 + off)) as Hr. revert Hr. generalize (SysState.s64 (p0 + off)). intros q Hr.
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? q)) eqn:E3; [intros Hc; discriminate Hc|].
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) && (GzStateS.gz_how g =? GzStateS.COPY)); [intros Hc; discriminate Hc|].
  destruct (Z.ltb_spec q (GzStateS.gz_pos g)) as [H5|H5]; [destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); intros Hc; discriminate Hc|].
  intros Hc. injection Hc as <-.
  apply Bool.andb_false_iff in E3. unfold GzSeekM.GZ_OFF_MAX in *.
  destruct E3 as [E3|E3]; apply Z.ltb_ge in E3; split; pw_lia50.
Qed.

 
Lemma plan_copy_ru : forall g off wh disp pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  GzStateS.gz_mode g = GzStateS.GZ_READ.
Proof.
  intros g off wh disp pos. unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|]. destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  match goal with |- context [if wh =? SysState.SEEK_SET then 0 else ?e] =>
    generalize (if wh =? SysState.SEEK_SET then 0 else e); intros p0 end.
  destruct ((0 <? p0) && (GzSeekM.GZ_OFF_MAX - p0 <? off)); [intros Hc; discriminate Hc|].
  destruct (off <? SysState.s64 (- p0)); [intros Hc; discriminate Hc|].
  generalize (SysState.s64 (p0 + off)). intros q.
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? q)); [intros Hc; discriminate Hc|].
  destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [Mr|Mr]; [intros _; exact Mr|].
  cbn [andb]. destruct (q <? GzStateS.gz_pos g); intros Hc; discriminate Hc.
Qed.

 
Lemma plan_back_read_ru : forall g off wh pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack pos ->
  GzStateS.gz_mode g = GzStateS.GZ_READ.
Proof.
  intros g off wh pos. unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|]. destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  match goal with |- context [if wh =? SysState.SEEK_SET then 0 else ?e] =>
    generalize (if wh =? SysState.SEEK_SET then 0 else e); intros p0 end.
  destruct ((0 <? p0) && (GzSeekM.GZ_OFF_MAX - p0 <? off)); [intros Hc; discriminate Hc|].
  destruct (off <? SysState.s64 (- p0)); [intros Hc; discriminate Hc|].
  generalize (SysState.s64 (p0 + off)). intros q.
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? q)); [intros Hc; discriminate Hc|].
  destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [Mr|Mr]; [intros _; exact Mr|].
  cbn [andb]. destruct (q <? GzStateS.gz_pos g); intros Hc; discriminate Hc.
Qed.



Lemma plan_back_ru : forall g off wh pos, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g ->
  0 <= GzStateS.gz_have g <= 2 ^ 62 -> off < 2 ^ 63 ->
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack pos -> 0 <= pos <= GzSeekM.GZ_OFF_MAX.
Proof.
  intros g off wh pos [[Hsk Hph] Hsum] Hh Hoff.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_BND in Hsum.
  unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|]. destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  destruct (negb (_ || _)); [intros Hc; discriminate Hc|].
  match goal with |- context [if wh =? SysState.SEEK_SET then 0 else ?e] =>
    assert (Hp0 : - 2 ^ 62 <= (if wh =? SysState.SEEK_SET then 0 else e) <= 2 ^ 62);
    [| generalize dependent (if wh =? SysState.SEEK_SET then 0 else e); intros p0 Hp0] end.
  { destruct (wh =? SysState.SEEK_SET); [pw_lia50|].
    assert (Hx : - 2 ^ 62 <= GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0) <= 2 ^ 62)
      by (destruct (GzStateS.gz_past g =? 0); pw_lia50).
    rewrite (GzSeekM.s64_id _) by pw_lia50. exact Hx. }
  destruct ((0 <? p0) && (GzSeekM.GZ_OFF_MAX - p0 <? off)) eqn:E1; [intros Hc; discriminate Hc|].
  destruct (off <? SysState.s64 (- p0)) eqn:E2; [intros Hc; discriminate Hc|].
  rewrite (GzSeekM.s64_id (- p0)) in E2 by pw_lia50. apply Z.ltb_ge in E2.
  assert (Hq : 0 <= p0 + off <= GzSeekM.GZ_OFF_MAX).
  { apply Bool.andb_false_iff in E1. unfold GzSeekM.GZ_OFF_MAX in *. destruct E1 as [E1|E1]; apply Z.ltb_ge in E1; pw_lia50. }
  rewrite (GzSeekM.s64_id (p0 + off)) by (unfold GzSeekM.GZ_OFF_MAX in Hq; pw_lia50).
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? p0 + off)); [intros Hc; discriminate Hc|].
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) && (GzStateS.gz_how g =? GzStateS.COPY)); [intros Hc; discriminate Hc|].
  destruct (p0 + off <? GzStateS.gz_pos g); [| intros Hc; discriminate Hc].
  destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); intros Hc; [| discriminate Hc].
  injection Hc as <-. exact Hq.
Qed.

 
Lemma gzrewind_runL_R : forall g, OIdef.OI_D (ZO_gz g) ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) (GzStateS.gz_blks g)
    (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))
                     /\ ((fst res = -1 /\ snd res = g) \/ snd res = GzStateS.gz_reset_m g)).
Proof.
  intros g HOI.
  pose proof (proj1 (OIdef.OI_D_gz g) HOI) as (ND & _ & Hmem).
  unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g) eqn:Eok; cbv beta iota.
  - assert (Mr : GzStateS.gz_mode g = GzStateS.GZ_READ).
    { unfold GzSeekM.gzrewind_ok in Eok. apply andb_prop in Eok as [E _]. apply Z.eqb_eq in E. exact E. }
    apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0
             (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET)
             (fun r hk => if r =? -1 then ZIface.sret (-1, g)
                          else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (0, GzStateS.gz_reset_m g)))
             (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
    + apply (GzRunNoWf.gz_runL_sys_step_nowf ZHooksD.G0
               (fun s e => SysState.sys_lseek s e (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET)
               (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
      intros _. reflexivity.
    + intros r kept ->. destruct (r =? -1).
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
        split; [apply Permutation_refl| split; [exact HOI| left; split; reflexivity]].
      * apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g)
                 (fun _ _ => ZIface.sret (0, GzStateS.gz_reset_m g))
                 (GzStateS.gz_blks g) (fun _ kept => Permutation (GzStateS.gz_blks (GzStateS.gz_reset_m g)) kept)).
        -- unfold GzErrorS.gz_msg_free_h. destruct (GzStateS.gz_msg_freed g) as [b|] eqn:Ef.
           ++ assert (Em : exists s, GzStateS.gz_msg g = GzStateS.GzMsg b s).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s]; [intros Ef; discriminate Ef|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR); intros Ef; [discriminate Ef|]. injection Ef as <-. exists s. reflexivity. }
              destruct Em as [s Em].
              pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite Em in HM. cbn [GzErrorRun.msgblk app] in HM.
              assert (Hb : In b (GzStateS.gz_blks g)) by (apply (Permutation_in _ (Permutation_sym HM)); left; reflexivity).
              apply GzRunNoWf.gz_runL_free_nowf; [exact Hb|].
              etransitivity; [apply wk_blks_reset|]. symmetry. apply (Permutation_cons_inv (a := b)).
              etransitivity; [symmetry; apply (ZKillGzFactsQ.gz_rem1_perm b _ Hb)| exact HM].
           ++ apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
              assert (En : GzStateS.gz_msg g = GzStateS.GzNoMsg).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s] eqn:Em; [intros _; reflexivity|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR) eqn:EE; intros Ef; [| discriminate Ef].
                apply Z.eqb_eq in EE. pose proof (Hmem EE) as HN. congruence. }
              etransitivity; [apply wk_blks_reset|]. pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite En in HM.
              cbn [GzErrorRun.msgblk app] in HM. symmetry. exact HM.
        -- intros [] kept Hk. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
           split; [exact Hk| split; [apply wk_OI_reset; [exact Mr| exact HOI]| right; reflexivity]].
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
    split; [apply Permutation_refl| split; [exact HOI| left; split; reflexivity]].
Qed.



Lemma gzseek_run_nowfB : forall g off wh, OIdef.OI_D (ZO_gz g) ->
  (GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g) -> off < 2 ^ 63 ->
  GzRunNoWf.gz_runS_nowf 0 0 ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g off wh) (GzStateS.gz_blks g)
    (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))).
Proof.
  intros g off wh HOI HB Hoff. apply GzRunNoWf.gz_runS_of_runL_nowf.
  pose proof (proj1 (OIdef.OI_D_gz g) HOI) as (ND & _ & Hmem).
  unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:Ep; cbv beta iota.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [apply Permutation_refl| exact HOI].
  - pose proof (plan_copy_ru g off wh disp pos Ep) as Mr.
    apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0
             (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) disp SysState.SEEK_CUR)
             (fun r hk => if r =? -1 then ZIface.sret (-1, g)
                          else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (pos, GzSeekM.gz_seek_copy g pos)))
             (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
    + apply (GzRunNoWf.gz_runL_sys_step_nowf ZHooksD.G0
               (fun s e => SysState.sys_lseek s e (GzStateS.gz_fd g) disp SysState.SEEK_CUR)
               (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g)).
      intros _. reflexivity.
    + intros r kept ->. destruct (r =? -1).
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [apply Permutation_refl| exact HOI].
      * apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g)
                 (fun _ _ => ZIface.sret (pos, GzSeekM.gz_seek_copy g pos))
                 (GzStateS.gz_blks g) (fun _ kept => Permutation (GzStateS.gz_blks (GzSeekM.gz_seek_copy g pos)) kept)).
        -- unfold GzErrorS.gz_msg_free_h. destruct (GzStateS.gz_msg_freed g) as [b|] eqn:Ef.
           ++ assert (Em : exists s, GzStateS.gz_msg g = GzStateS.GzMsg b s).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s]; [intros Ef; discriminate Ef|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR); intros Ef; [discriminate Ef|]. injection Ef as <-. exists s. reflexivity. }
              destruct Em as [s Em].
              pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite Em in HM. cbn [GzErrorRun.msgblk app] in HM.
              assert (Hb : In b (GzStateS.gz_blks g)) by (apply (Permutation_in _ (Permutation_sym HM)); left; reflexivity).
              apply GzRunNoWf.gz_runL_free_nowf; [exact Hb|].
              etransitivity; [apply wk_blks_copy_ru|]. symmetry. apply (Permutation_cons_inv (a := b)).
              etransitivity; [symmetry; apply (ZKillGzFactsQ.gz_rem1_perm b _ Hb)| exact HM].
           ++ apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
              assert (En : GzStateS.gz_msg g = GzStateS.GzNoMsg).
              { revert Ef. unfold GzStateS.gz_msg_freed. destruct (GzStateS.gz_msg g) as [|b' s] eqn:Em; [intros _; reflexivity|].
                destruct (GzStateS.gz_err g =? Z_MEM_ERROR) eqn:EE; intros Ef; [| discriminate Ef].
                apply Z.eqb_eq in EE. pose proof (Hmem EE) as HN. congruence. }
              etransitivity; [apply wk_blks_copy_ru|]. pose proof (GzErrorRun.gz_blks_msg g) as HM. rewrite En in HM.
              cbn [GzErrorRun.msgblk app] in HM. symmetry. exact HM.
        -- intros [] kept Hk. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
           split; [exact Hk| apply wk_OI_seek_copy_ru; [exact Mr| exact HOI]].
  - pose proof (plan_back_read_ru g off wh pos Ep) as Mr.
    pose proof (plan_back_ru g off wh pos (HB Mr) (have_rng_ru g HOI Mr) Hoff Ep) as Hpos.
    apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g)
             (fun p _ => let '(rr, g1) := p in
                         if rr =? -1 then ZIface.sret (-1, g1) else ZIface.sret (GzSeekM.gz_seek_tail g1 pos))
             (GzStateS.gz_blks g)
             (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))
                              /\ ((fst res = -1 /\ snd res = g) \/ snd res = GzStateS.gz_reset_m g))).
    + exact (gzrewind_runL_R g HOI).
    + intros [rr g1] kept (Hp1 & HO1 & Hc1). cbn [fst snd] in Hp1, HO1, Hc1. cbv beta iota.
      destruct (Z.eqb_spec rr (-1)) as [Er|Er]; cbv beta iota.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [exact Hp1| exact HO1].
      * destruct Hc1 as [[E1 _]|E1]; [contradiction|]. subst g1.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
        destruct (tail_keep_ru (GzStateS.gz_reset_m g) pos _ eq_refl) as (Eb & _).
        split; [rewrite Eb; exact Hp1|].
        apply wk_OI_seek_tail_ru; [exact HO1| |]; rewrite (proj1 (GzSeekM.gz_reset_m_pos_have g)); lia.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
    destruct (plan_tail_ru g off wh pos Ep) as [H1 H2].
    destruct (tail_keep_ru g pos _ eq_refl) as (Eb & _).
    split; [rewrite Eb; apply Permutation_refl| exact (wk_OI_seek_tail_ru g pos HOI H1 H2)].
Qed.

 
 
 
Section Arms.
  Variable zstepD : N -> MDP Z.
  Hypothesis AM : arm_model zstepD ZKD ZKI ZKG libinvSD.
  Hypothesis GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt.


  Lemma zsteps_44 : forall sc, ZSTEPS sc 44%N =
    @GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_44_gen : forall sc, armPSD sc 44%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_44.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 9 d); [lia|]. unfold GzWriteArmS.op_gz_write.
     
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ZArmsFactsP.stageD_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 SC_IO K_RAW D1 L1 P1)|
                             apply BudKeepA.KH_stage| apply DinvKeepZ.KB_stage]. }
    intros bs d2 [((Hbytes & Hlen) & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M12. cbn [Z.add] in M12.
    pose proof M12 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M12) as P2.
    eapply bind_stGv.
    { eapply wk_step_keepP; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag| apply DinvKeepS.KB_flag].
      eapply dspecP_post; [apply (ArmKitP.dsl_flag_mf zstepD ZKD ZKI ZKG libinvSD AM X d2 D2 L2 P2)|].
      intros b d' s mo H. exact H. }
    intros sent d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d2 d3 M12 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    cbv zeta. unfold GzWriteArmS.gzw_of.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    set (len := if sent then GzWriteArmS.GZW_SENT_LEN else Z.of_nat (length bs)).
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    assert (Hn32 : 0 <= len < 2 ^ 32).
    { unfold len, GzWriteArmS.GZW_SENT_LEN. destruct sent; [lia|]. unfold SC_IO in Hlen. lia. }
    assert (Hsrc : len < 2 ^ 31 -> len <= zlen bs /\ GzWrite_m.byte_list bs).
    { intros Hl. unfold len in *. destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN in Hl; lia|].
      split; [unfold zlen; lia| exact Hbytes]. }
    eapply (zliftS_hstore_mf2W (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g sc bs len)
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (GzWritePf.gzwrite_run g sc bs len Hmw Hn32 Hsrc) (GzWriteHaveKeepPf.gzwrite_run_h g sc bs len Hmw Hn32 Hsrc))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzwrite_big g sc bs len Hmw Hn32 Hsrc ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ && _)%bool; cbv; split; discriminate.
  Qed.

  Lemma armLS_44_gen : forall sc, armLSD sc 44%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_44.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 9 d); [exact HX| lia|]. unfold GzWriteArmS.op_gz_write.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ZArmsFactsL.stageD_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 SC_IO K_RAW D1 L1 P1)|
                             apply BudKeepA.KH_stage| apply DinvKeepZ.KB_stage]. }
    intros bs d2 [((Hbytes & Hlen) & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M12. cbn [Z.add] in M12.
    pose proof M12 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M12) as P2.
    eapply bind_stQv.
    { eapply wk_step_keepL; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag| apply DinvKeepS.KB_flag].
      eapply dspecL_post; [apply (ArmKitL.dsl_flag_mf zstepD ZKD ZKI ZKG libinvSD AM X d2 D2 L2 P2)|].
      intros b d' s mo H. exact H. }
    intros sent d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d2 d3 M12 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    cbv zeta. unfold GzWriteArmS.gzw_of.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    set (len := if sent then GzWriteArmS.GZW_SENT_LEN else Z.of_nat (length bs)).
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    assert (Hn32 : 0 <= len < 2 ^ 32).
    { unfold len, GzWriteArmS.GZW_SENT_LEN. destruct sent; [lia|]. unfold SC_IO in Hlen. lia. }
    assert (Hsrc : len < 2 ^ 31 -> len <= zlen bs /\ GzWrite_m.byte_list bs).
    { intros Hl. unfold len in *. destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN in Hl; lia|].
      split; [unfold zlen; lia| exact Hbytes]. }
    eapply (zliftS_hstore_mfL2W (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g sc bs len)
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (GzWritePf.gzwrite_run g sc bs len Hmw Hn32 Hsrc) (GzWriteHaveKeepPf.gzwrite_run_h g sc bs len Hmw Hn32 Hsrc))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzwrite_big g sc bs len Hmw Hn32 Hsrc ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ && _)%bool; cbv; split; discriminate.
  Qed.

  Lemma zsteps_45 : forall sc, ZSTEPS sc 45%N =
    @GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc.
  Proof using. intros sc. reflexivity. Qed.
  Lemma zsteps_46 : forall sc, ZSTEPS sc 46%N = @GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.
  Lemma zsteps_47 : forall sc, ZSTEPS sc 47%N = @GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

   
  Lemma armPS_45_gen : forall sc, armPSD sc 45%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_45.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 9 d); [lia|]. unfold GzPutArmsS.op_gz_fwrite.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ZArmsFactsP.stageD_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 SC_IO K_RAW D1 L1 P1)|
                             apply BudKeepA.KH_stage| apply DinvKeepZ.KB_stage]. }
    intros bs d2 [((Hbytes & Hlen) & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M12. cbn [Z.add] in M12.
    pose proof M12 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M12) as P2.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d2 17 D2 L2 P2)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros size0 d2' [(Hs & M2') (Eh2' & Eb2' & Et2')].
    pose proof (wk_MP_join 0 0 d d2 d2' M12 M2' ltac:(lia) ltac:(lia)) as M12'. cbn [Z.add] in M12'.
    pose proof M12' as (D2' & L2' & F2'). pose proof (ArmKitP.MP_pc _ _ _ _ M12') as P2'.
    eapply bind_stGv.
    { eapply wk_step_keepP; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag| apply DinvKeepS.KB_flag].
      eapply dspecP_post; [apply (ArmKitP.dsl_flag_mf zstepD ZKD ZKI ZKG libinvSD AM X d2' D2' L2' P2')|].
      intros b d' s mo H. exact H. }
    intros ov d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d2' d3 M12' M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    cbv zeta. unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2', Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2', Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    assert (Hs17 : (size0 < 17)%N) by (apply Hs; discriminate).
    remember (Z.of_nat (length bs)) as n eqn:En.
    remember (Z.of_N size0) as size eqn:Esz.
    assert (Hn0 : 0 <= n <= 32768) by (rewrite En; unfold SC_IO in Hlen; lia).
    assert (Hsz0 : 0 <= size < 17) by (rewrite Esz; lia).
    pose proof (wk_nitems n size ltac:(lia) ltac:(lia)) as Hnit.
    assert (Hsz : 0 <= (if ov then 4294967297 else size) < 2 ^ 64) by (destruct ov; lia).
    assert (Hni : 0 <= (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 64) by (destruct ov; lia).
    assert (Hdis : (if ov then 4294967297 else size) = 0 \/
                   2 ^ 64 <= (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) \/
                   (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 31).
    { destruct ov; [right; left; lia|]. destruct (Z.eq_dec size 0) as [E0|E0]; [left; exact E0| right; right; lia]. }
    assert (Hsrc : 0 < (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 31 ->
                   (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) <= GzWrite_m.zlen bs
                   /\ GzWrite_m.byte_list bs).
    { destruct ov; [intros Hc; lia|]. intros _. split; [unfold GzWrite_m.zlen; rewrite <- En; lia| exact Hbytes]. }
    eapply (zliftS_hstore_mf2W (fun hk => GzPut_m.gzfwrite_m hk g sc bs (if ov then 4294967297 else size)
                                              (if ov then 4294967296 else (if size =? 0 then n else n / size)))
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_fwrite_run g sc bs _ _ Hmw Hsz Hni Hdis Hsrc) (GzWriteHaveKeepPf.gzfwrite_run_h g sc bs _ _ Hmw Hsz Hni Hdis Hsrc))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzfwrite_big g sc bs _ _ Hmw Hsz Hni Hdis Hsrc ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ && _)%bool; cbv; split; discriminate.
  Qed.

  Lemma armLS_45_gen : forall sc, armLSD sc 45%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_45.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 9 d); [exact HX| lia|]. unfold GzPutArmsS.op_gz_fwrite.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ZArmsFactsL.stageD_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 SC_IO K_RAW D1 L1 P1)|
                             apply BudKeepA.KH_stage| apply DinvKeepZ.KB_stage]. }
    intros bs d2 [((Hbytes & Hlen) & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M12. cbn [Z.add] in M12.
    pose proof M12 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M12) as P2.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d2 17 D2 L2 P2)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros size0 d2' [(Hs & M2') (Eh2' & Eb2' & Et2')].
    pose proof (wk_MPL_join 0 0 d d2 d2' M12 M2' ltac:(lia) ltac:(lia)) as M12'. cbn [Z.add] in M12'.
    pose proof M12' as (D2' & L2' & F2'). pose proof (ArmKitL.MPL_pc _ _ _ _ M12') as P2'.
    eapply bind_stQv.
    { eapply wk_step_keepL; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag| apply DinvKeepS.KB_flag].
      eapply dspecL_post; [apply (ArmKitL.dsl_flag_mf zstepD ZKD ZKI ZKG libinvSD AM X d2' D2' L2' P2')|].
      intros b d' s mo H. exact H. }
    intros ov d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d2' d3 M12' M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    cbv zeta. unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2', Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2', Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    assert (Hs17 : (size0 < 17)%N) by (apply Hs; discriminate).
    remember (Z.of_nat (length bs)) as n eqn:En.
    remember (Z.of_N size0) as size eqn:Esz.
    assert (Hn0 : 0 <= n <= 32768) by (rewrite En; unfold SC_IO in Hlen; lia).
    assert (Hsz0 : 0 <= size < 17) by (rewrite Esz; lia).
    pose proof (wk_nitems n size ltac:(lia) ltac:(lia)) as Hnit.
    assert (Hsz : 0 <= (if ov then 4294967297 else size) < 2 ^ 64) by (destruct ov; lia).
    assert (Hni : 0 <= (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 64) by (destruct ov; lia).
    assert (Hdis : (if ov then 4294967297 else size) = 0 \/
                   2 ^ 64 <= (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) \/
                   (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 31).
    { destruct ov; [right; left; lia|]. destruct (Z.eq_dec size 0) as [E0|E0]; [left; exact E0| right; right; lia]. }
    assert (Hsrc : 0 < (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) < 2 ^ 31 ->
                   (if ov then 4294967297 else size) * (if ov then 4294967296 else (if size =? 0 then n else n / size)) <= GzWrite_m.zlen bs
                   /\ GzWrite_m.byte_list bs).
    { destruct ov; [intros Hc; lia|]. intros _. split; [unfold GzWrite_m.zlen; rewrite <- En; lia| exact Hbytes]. }
    eapply (zliftS_hstore_mfL2W (fun hk => GzPut_m.gzfwrite_m hk g sc bs (if ov then 4294967297 else size)
                                               (if ov then 4294967296 else (if size =? 0 then n else n / size)))
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_fwrite_run g sc bs _ _ Hmw Hsz Hni Hdis Hsrc) (GzWriteHaveKeepPf.gzfwrite_run_h g sc bs _ _ Hmw Hsz Hni Hdis Hsrc))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzfwrite_big g sc bs _ _ Hmw Hsz Hni Hdis Hsrc ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ && _)%bool; cbv; split; discriminate.
  Qed.

   
  Lemma armPS_46_gen : forall sc, armPSD sc 46%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_46.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 17 d); [lia|]. unfold GzPutArmsS.op_gz_putc.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16].
      eapply dspecP_post; [apply (ArmKitP.dsl_u16_mf zstepD ZKD ZKI ZKG libinvSD AM X d1 D1 L1 P1)|].
      intros b d' s mo H. exact H. }
    intros c d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d1 d3 M1 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    eapply (zliftS_hstore_mf2W (fun hk => GzPut_m.gzputc_m hk g GzPutArmsS.GZ_ADDR_ANY c)
              _ X 0 16 16 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_putc_run g GzPutArmsS.GZ_ADDR_ANY c Hmw) (GzWriteHaveKeepPf.gzputc_run_h g GzPutArmsS.GZ_ADDR_ANY c Hmw))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzputc_big g GzPutArmsS.GZ_ADDR_ANY c Hmw ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d5); [exact M5| lia|].
      destruct (_ <? 0); cbv; split; discriminate.
  Qed.

   
  Lemma armPS_47_gen : forall sc, armPSD sc 47%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_47.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 9 d); [lia|]. unfold GzPutArmsS.op_gz_puts.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_cstr_mfv zstepD AM X d1 4096 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_cstr| apply DinvKeepZ.KB_cstr]. }
    intros so d3 [(M3 & Hcs) (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d1 d3 M1 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    destruct so as [cs|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    cbv zeta.
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    pose proof (GzPutDinvS.cstr_bytes cs (Hcs cs eq_refl)) as Hstr.
    eapply (zliftS_hstore_mf2W (fun hk => GzPut_m.gzputs_m hk g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs))
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_puts_run g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr) (GzWriteHaveKeepPf.gzputs_run_h g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzputs_big g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ <? 0); cbv; split; discriminate.
  Qed.

  Lemma armLS_47_gen : forall sc, armLSD sc 47%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_47.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 9 d); [exact HX| lia|]. unfold GzPutArmsS.op_gz_puts.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_cstr_mfvL zstepD AM X d1 4096 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_cstr| apply DinvKeepZ.KB_cstr]. }
    intros so d3 [(M3 & Hcs) (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d1 d3 M1 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]).
    destruct so as [cs|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 9 d d3); [exact M03| lia| cbv; split; discriminate]].
    cbv zeta.
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    pose proof (GzPutDinvS.cstr_bytes cs (Hcs cs eq_refl)) as Hstr.
    eapply (zliftS_hstore_mfL2W (fun hk => GzPut_m.gzputs_m hk g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs))
              _ X 0 8 8 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_puts_run g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr) (GzWriteHaveKeepPf.gzputs_run_h g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzputs_big g GzPutArmsS.GZ_ADDR_ANY _ Hmw Hstr ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 8) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 8 + 1) 9 d d5); [exact M5| lia|].
      destruct (_ <? 0); cbv; split; discriminate.
  Qed.

  Lemma zsteps_49 : forall sc, ZSTEPS sc 49%N = @ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_49_gen : forall sc, armPSD sc 49%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_49.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 17 d); [lia|]. unfold ArmsGz4951S.op_gz_flush.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 9 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros c d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d2); [exact M02| lia| cbv; split; discriminate]).
    assert (Hp2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    eapply (zliftS_hstore_mf2W (fun hk => GzFlushM.gzflush_m hk g (Z.of_N c - 1))
              _ X 0 16 16 d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M02| lia| lia| lia| exact Hal| exact Hn| exact Hp2| exact Hwf2|
       eapply (wk_runS_mfact _ _ _ _ _ _ (fun a : Z * GzStateS.gzst => GzStateS.gz_have (snd a) = GzStateS.gz_have g)); [apply GzRunFacts.gz_runS_of_runL; apply gzflush_runL_w; exact Hmw| intros gh0 [r0 g0] gh1 E0; exact (GzWriteHaveKeepPf.gzflush_m_h_thm _ _ g _ gh0 r0 g0 gh1 E0)]| | |].
    - intros a kept [[Hperm Hor] Hh] HND. split; [exact Hperm|].
      destruct Hor as [[Wk Mw]| E]; [exact (wk_OI_wokw_g g _ kept HOI Mw Wk Hh Hperm HND)| rewrite E; exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [[Hperm _] _].
      apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Hp2 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F2). lia.
      + apply gz_bigok_rev_n.
        exact (gzflush_big g _ Hmw ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d5); [exact M5| lia|].
      destruct (_ =? 0); cbv; split; discriminate.
  Qed.

  Lemma zsteps_52 : forall sc, ZSTEPS sc 52%N = @ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_52_gen : forall sc, armPSD sc 52%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_52.
    apply (walkP_specP X 1 d); [cbv; discriminate|].
    unfold ArmsGzqS.op_gz_tell.
    eapply (ArmKitP.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitP.mf_refl; lia]].
    - intros d' D' L' P'. eapply dspecP_post; [apply (gzq_handle_mfv zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + cbv zeta. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d3 M3. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d3); [exact M3| lia|].
        destruct (_ <? 0); cbv; split; discriminate.
      + apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.
  Lemma armLS_52_gen : forall sc, armLSD sc 52%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_52.
    apply (walkL_specL X 1 d); [exact HX| cbv; discriminate|].
    unfold ArmsGzqS.op_gz_tell.
    eapply (ArmKitL.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitL.mfL_refl; lia]].
    - intros d' D' L' P'. eapply dspecL_post; [apply (gzq_handle_mfL zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + cbv zeta. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d3 M3. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d3); [exact M3| lia|].
        destruct (_ <? 0); cbv; split; discriminate.
      + apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

   
  Lemma zsteps_54 : forall sc, ZSTEPS sc 54%N = @ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.
  Lemma armPS_54_gen : forall sc, armPSD sc 54%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_54.
    apply (walkP_specP X 1 d); [cbv; discriminate|]. unfold ArmsGzqS.op_gz_eof.
    eapply (ArmKitP.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitP.mf_refl; lia]].
    - intros d' D' L' P'. eapply dspecP_post; [apply (gzq_handle_mfv zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d3 M3. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d3); [exact M3| lia| cbv; split; discriminate].
      + apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.
  Lemma armLS_54_gen : forall sc, armLSD sc 54%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_54.
    apply (walkL_specL X 1 d); [exact HX| cbv; discriminate|]. unfold ArmsGzqS.op_gz_eof.
    eapply (ArmKitL.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitL.mfL_refl; lia]].
    - intros d' D' L' P'. eapply dspecL_post; [apply (gzq_handle_mfL zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d3 M3. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d3); [exact M3| lia| cbv; split; discriminate].
      + apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

   
  Lemma zsteps_57 : forall sc, ZSTEPS sc 57%N = @ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.
  Lemma armPS_57_gen : forall sc, armPSD sc 57%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_57.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkP_specP X 2 d); [lia|]. unfold ArmsGzqS.op_gz_error.
    eapply (ArmKitP.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitP.mf_refl; lia]].
    - intros d' D' L' P'. eapply dspecP_post; [apply (gzq_handle_mfv zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + cbv zeta. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| lia|].
        intros d3 M3. destruct (GzqS.gz_msgstr g) as [bs|].
        * unfold zreport, dsl_report.
          eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 1 d d3); [exact M3| lia| lia|].
          intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 2 2 d d4); [exact M4| lia| cbv; split; discriminate].
        * eapply (ArmKitP.step_mf libinvSD _ _ X 1 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD tt X d' D' L' P')|].
          intros [] d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 1 2 d d4); [exact M4| lia| cbv; split; discriminate].
      + apply (ArmKitP.ret_rc_mf libinvSD X 0 2 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.
  Lemma armLS_57_gen : forall sc, armLSD sc 57%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_57.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkL_specL X 2 d); [exact HX| lia|]. unfold ArmsGzqS.op_gz_error.
    eapply (ArmKitL.stepv_mf libinvSD _ _ X 0 d d (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitL.mfL_refl; lia]].
    - intros d' D' L' P'. eapply dspecL_post; [apply (gzq_handle_mfL zstepD AM X d' D' L' P')|].
      intros h d1 s mo [M G]. split; [split; [exact I| exact M]| exact G].
    - intros h d2 _ M2. destruct h as [[[slot n] g]|].
      + cbv zeta. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d2); [exact M2| lia| lia|].
        intros d3 M3. destruct (GzqS.gz_msgstr g) as [bs|].
        * unfold zreport, dsl_report.
          eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 1 d d3); [exact M3| lia| lia|].
          intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 2 2 d d4); [exact M4| lia| cbv; split; discriminate].
        * eapply (ArmKitL.step_mf libinvSD _ _ X 1 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD tt X d' D' L' P')|].
          intros [] d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 1 2 d d4); [exact M4| lia| cbv; split; discriminate].
      + apply (ArmKitL.ret_rc_mf libinvSD X 0 2 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.
  Lemma zsteps_56 : forall sc, ZSTEPS sc 56%N = @ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_56_gen : forall sc, armPSD sc 56%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_56.
    apply (walkP_specP X 1 d); [cbv; discriminate|]. unfold ArmsGzqS.op_gz_clearerr.
    eapply bind_stGv; [apply (wk_gzq_handle_slot zstepD AM X d D L P)|].
    intros h d2 (M2 & HS). destruct h as [[[slot n] g]|].
    - destruct (HS slot n g eq_refl) as [Hp Hn].
      pose proof (wk_slot_OI d2 slot g (proj1 (proj2 M2)) Hp) as HOI.
      pose proof (proj1 (OIdef.OI_D_gz g) HOI) as (_ & _ & Hmem).
      eapply (zliftS_hstore_mf (fun hk => GzqM.gzclearerr_hm hk g) (fun g1 => g1) _ X 0 0 0 d d2 ZHooksD.G0 slot n g
                (GzqRun.gzclearerr_rel g));
        [exact M2| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Hp| | | |].
      + apply GzRunNoWf.gz_runS_of_runL_nowf. apply GzqRun.gzclearerr_run_nowf; [exact Hmem| apply Permutation_refl].
      + intros g1 kept [Hperm ->] _. split; [exact Hperm| apply wk_OI_clearerr; exact HOI].
      + intros g1 es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d2 slot g g1 es ps (proj1 (proj2 M2)) Hp); [lia| exact Hperm].
      + intros g1 d3 M3. replace (0 + 0) with 0 in M3 by reflexivity. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3);
          [exact M3| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia| cbv; split; discriminate].
    - apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma armLS_56_gen : forall sc, armLSD sc 56%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_56.
    apply (walkL_specL X 1 d); [exact HX| cbv; discriminate|]. unfold ArmsGzqS.op_gz_clearerr.
    eapply bind_stQv; [apply (wk_gzq_handle_slotL zstepD AM X d D L P)|].
    intros h d2 (M2 & HS). destruct h as [[[slot n] g]|].
    - destruct (HS slot n g eq_refl) as [Hp Hn].
      pose proof (wk_slot_OI d2 slot g (proj1 (proj2 M2)) Hp) as HOI.
      pose proof (proj1 (OIdef.OI_D_gz g) HOI) as (_ & _ & Hmem).
      eapply (zliftS_hstore_mfL (fun hk => GzqM.gzclearerr_hm hk g) (fun g1 => g1) _ X 0 0 0 d d2 ZHooksD.G0 slot n g
                (GzqRun.gzclearerr_rel g));
        [exact M2| lia| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Hp| | | |].
      + apply GzRunNoWf.gz_runS_of_runL_nowf. apply GzqRun.gzclearerr_run_nowf; [exact Hmem| apply Permutation_refl].
      + intros g1 kept [Hperm ->] _. split; [exact Hperm| apply wk_OI_clearerr; exact HOI].
      + intros g1 es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d2 slot g g1 es ps (proj1 (proj2 M2)) Hp); [lia| exact Hperm].
      + intros g1 d3 M3. replace (0 + 0) with 0 in M3 by reflexivity. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3);
          [exact M3| lia| assert (HO : ARM_OUT_MAX = 15296) by reflexivity; lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia| cbv; split; discriminate].
    - apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.
  Lemma zsteps_53 : forall sc, ZSTEPS sc 53%N = @ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_53_gen : forall sc, armPSD sc 53%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_53.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkP_specP X 1 d); [lia|]. unfold ArmsGzqS.op_gz_offset.
    eapply bind_stGv; [apply (wk_gzq_handle_slot zstepD AM X d D L P)|].
    intros h d2 (M2 & _). destruct h as [[[slot n] g]|].
    - destruct (GzqS.gz_valid g).
      + eapply (zliftS_mf0 _ _ X 0 0 d d2 ZHooksD.G0 (fun _ _ => True));
          [exact M2| unfold ARM_TICKS_MAX; lia| exact Hal| apply gzoffset_lseek_run_nowf|].
        intros r d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
      + eapply (ArmKitP.step_mf libinvSD _ _ X 0 d d2); [exact M2| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD (-1) X d' D' L' P')|].
        intros r d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
    - apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma armLS_53_gen : forall sc, armLSD sc 53%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_53.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkL_specL X 1 d); [exact HX| lia|]. unfold ArmsGzqS.op_gz_offset.
    eapply bind_stQv; [apply (wk_gzq_handle_slotL zstepD AM X d D L P)|].
    intros h d2 (M2 & _). destruct h as [[[slot n] g]|].
    - destruct (GzqS.gz_valid g).
      + eapply (zliftS_mfL0 _ _ X 0 0 d d2 ZHooksD.G0 (fun _ _ => True));
          [exact M2| unfold ARM_TICKS_MAX; lia| exact Hal| apply gzoffset_lseek_run_nowf|].
        intros r d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
      + eapply (ArmKitL.step_mf libinvSD _ _ X 0 d d2); [exact M2| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD (-1) X d' D' L' P')|].
        intros r d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
    - apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

   
   
   
  Lemma zsteps_51 : forall sc, ZSTEPS sc 51%N = @ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_51_gen : forall sc, armPSD sc 51%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_51.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkP_specP X 1 d); [lia|]. unfold ArmsGz4951S.op_gz_rewind.
    eapply bind_stGv; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|].
    intros w d2 (M2 & HW). destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d2) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate]).
      pose proof (wk_slot_OI d2 slot g (proj1 (proj2 M2)) Ho) as HOI.
      eapply (zliftS_hstore_mf2 (fun hk => GzSeekM.gzrewind_m hk g) _ X 0 0 0 d d2 ZHooksD.G0 slot
                (h_n (nthN slot (d_h d2) h_empty)) g
                (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))));
        [exact M2| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Ho| | | |].
      + apply gzrewind_run_nowf. exact HOI.
      + intros a kept H _. exact H.
      + intros a es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d2 slot g (snd a) es ps (proj1 (proj2 M2)) Ho); [lia| exact Hperm].
      + intros r g1 d3 M3. replace (0 + 0) with 0 in M3 by reflexivity. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
    - apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma armLS_51_gen : forall sc, armLSD sc 51%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_51.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkL_specL X 1 d); [exact HX| lia|]. unfold ArmsGz4951S.op_gz_rewind.
    eapply bind_stQv; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|].
    intros w d2 (M2 & HW). destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d2) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate]).
      pose proof (wk_slot_OI d2 slot g (proj1 (proj2 M2)) Ho) as HOI.
      eapply (zliftS_hstore_mfL2 (fun hk => GzSeekM.gzrewind_m hk g) _ X 0 0 0 d d2 ZHooksD.G0 slot
                (h_n (nthN slot (d_h d2) h_empty)) g
                (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))));
        [exact M2| lia| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Ho| | | |].
      + apply gzrewind_run_nowf. exact HOI.
      + intros a kept H _. exact H.
      + intros a es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d2 slot g (snd a) es ps (proj1 (proj2 M2)) Ho); [lia| exact Hperm].
      + intros r g1 d3 M3. replace (0 + 0) with 0 in M3 by reflexivity. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d4); [exact M4| lia|]. destruct (r <? 0); cbv; split; discriminate.
    - apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma zsteps_58 : forall sc, ZSTEPS sc 58%N = @GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

   
  Local Ltac tailP X d d4 M4 k K :=
    eapply (ArmKitP.step_mf libinvSD _ _ X k d d4);
      [exact M4| intros ? ?D' ?L' ?P'; eapply dspecP_post;
                 [apply (ArmKitP.tget_mfv libinvSD X _ D' L' P')| intros ? ? ? ? [[_ ?M'] ?HG]; split; [exact M'| exact HG]]|];
    let d5 := fresh "d5" in let M5 := fresh "M5" in intros ? d5 M5; unfold znote;
    eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X k d d5); [exact M5| lia| lia|];
    let d6 := fresh "d6" in let M6 := fresh "M6" in intros d6 M6;
    apply (ArmKitP.ret_rc_mf libinvSD X (k + 1) K d d6); [exact M6| lia|];
    destruct (_ =? 0); cbv; split; discriminate.
  Local Ltac tailL X d d4 M4 k K :=
    eapply (ArmKitL.step_mf libinvSD _ _ X k d d4);
      [exact M4| intros ? ?D' ?L' ?P'; eapply dspecL_post;
                 [apply (ArmKitL.tget_mfv libinvSD X _ D' L' P')| intros ? ? ? ? [[_ ?M'] ?HG]; split; [exact M'| exact HG]]|];
    let d5 := fresh "d5" in let M5 := fresh "M5" in intros ? d5 M5; unfold znote;
    eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X k d d5); [exact M5| lia| lia|];
    let d6 := fresh "d6" in let M6 := fresh "M6" in intros d6 M6;
    apply (ArmKitL.ret_rc_mf libinvSD X (k + 1) K d d6); [exact M6| lia|];
    destruct (_ =? 0); cbv; split; discriminate.

  Lemma armPS_58_gen : forall sc, armPSD sc 58%N.
  Proof using AM GZ.
    intros sc d X Hk Hne Hfs Hwf Htie D L (P & Hal & Hob). rewrite zsteps_58. specialize (Htie eq_refl).
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 16 d); [lia|]. unfold GzCloseArmS.op_gz_close.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 3 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros v d2 [(Hv & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 16 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 16 d d2); [exact M02| lia| cbv; split; discriminate]).
    cbv zeta.
    assert (Hp2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    destruct (ZKillGzFactsP.LIBG_libinvD OIdef.OI_D (fun o H => H) d1 slot g D1 L1 Ho) as [Hok _].
    pose proof (lift_at_nowf _ _ _ _ _ _ d2 (GZ g Hok)) as LA.
    assert (Htie1 : (GzStateS.gz_mode g = GzStateS.GZ_READ /\ h_n (nthN slot (d_h d1) h_empty) = DslZlibS.GZ_R) \/
                    (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ h_n (nthN slot (d_h d1) h_empty) = DslZlibS.GZ_W)).
    { apply (Htie (nthN slot (d_h d1) h_empty) g); [rewrite <- Eh1; exact (wk_nth_in _ _ _ Ho)| exact Ho]. }
    assert (Hv3 : (v = 0 \/ v = 1 \/ v = 2)%N) by (assert (Hv' : (v < 3)%N) by (apply Hv; discriminate); lia).
    unfold GzCloseArmS.gzc_closes, GzCloseArmS.gzc_call.
    destruct Hv3 as [ -> | [ -> | -> ] ]; cbn [N.eqb Pos.eqb orb andb].
    -  
      eapply (wk_forget_core (fun hk => GzCloseM.gzclose_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
        [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| exact LA|].
      intros r d4 M4. tailP X d d4 M4 (0 + 15) 16.
    -  
      destruct Htie1 as [[Mr Hr]|[Mw Hw]]; rewrite ?Hr, ?Hw, ?Mr, ?Mw.
      + rewrite !Z.eqb_refl. cbn [orb].
        eapply (wk_forget_core (fun hk => GzCloseM.gzclose_r_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
          [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| |].
        { apply (wk_lift_at_conv _ _ (fun hk => GzCloseM.gzclose_m hk g)); [exact (wk_gzclose_r _ g _ Mr)| exact LA]. }
        intros r d4 M4. tailP X d d4 M4 (0 + 15) 16.
      + replace (DslZlibS.GZ_W =? DslZlibS.GZ_R) with false by reflexivity.
        replace (GzStateS.GZ_WRITE =? GzStateS.GZ_READ) with false by reflexivity. cbn [orb].
        eapply (ArmKitP.step_mf libinvSD _ _ X 0 d d2); [exact M02| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD (-2) X d' D' L' P')|].
        intros r d3 M3.
        eapply (ArmKitP.step_mf libinvSD _ _ X 0 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD tt X d' D' L' P')|].
        intros u d4 M4. tailP X d d4 M4 0 16.
    -  
      destruct Htie1 as [[Mr Hr]|[Mw Hw]]; rewrite ?Hr, ?Hw, ?Mr, ?Mw.
      + replace (DslZlibS.GZ_R =? DslZlibS.GZ_W) with false by reflexivity.
        replace (GzStateS.GZ_READ =? GzStateS.GZ_WRITE) with false by reflexivity. cbn [orb].
        eapply (ArmKitP.step_mf libinvSD _ _ X 0 d d2); [exact M02| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD (-2) X d' D' L' P')|].
        intros r d3 M3.
        eapply (ArmKitP.step_mf libinvSD _ _ X 0 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitP.ret_mf libinvSD tt X d' D' L' P')|].
        intros u d4 M4. tailP X d d4 M4 0 16.
      + rewrite !Z.eqb_refl. cbn [orb].
        eapply (wk_forget_core (fun hk => GzCloseM.gzclose_w_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
          [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| |].
        { apply (wk_lift_at_conv _ _ (fun hk => GzCloseM.gzclose_m hk g)); [exact (wk_gzclose_w _ g _ Mw)| exact LA]. }
        intros r d4 M4. tailP X d d4 M4 (0 + 15) 16.
  Qed.

  Lemma armLS_58_gen : forall sc, armLSD sc 58%N.
  Proof using AM GZ.
    intros sc d X Hk Hne Hfs Hwf Htie D L (P & Hal & Hob) HX. rewrite zsteps_58. specialize (Htie eq_refl).
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 16 d); [exact HX| lia|]. unfold GzCloseArmS.op_gz_close.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 3 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros v d2 [(Hv & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 16 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 16 d d2); [exact M02| lia| cbv; split; discriminate]).
    cbv zeta.
    assert (Hp2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    destruct (ZKillGzFactsP.LIBG_libinvD OIdef.OI_D (fun o H => H) d1 slot g D1 L1 Ho) as [Hok _].
    pose proof (lift_at_nowf _ _ _ _ _ _ d2 (GZ g Hok)) as LA.
    assert (Htie1 : (GzStateS.gz_mode g = GzStateS.GZ_READ /\ h_n (nthN slot (d_h d1) h_empty) = DslZlibS.GZ_R) \/
                    (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ h_n (nthN slot (d_h d1) h_empty) = DslZlibS.GZ_W)).
    { apply (Htie (nthN slot (d_h d1) h_empty) g); [rewrite <- Eh1; exact (wk_nth_in _ _ _ Ho)| exact Ho]. }
    assert (Hv3 : (v = 0 \/ v = 1 \/ v = 2)%N) by (assert (Hv' : (v < 3)%N) by (apply Hv; discriminate); lia).
    unfold GzCloseArmS.gzc_closes, GzCloseArmS.gzc_call.
    destruct Hv3 as [ -> | [ -> | -> ] ]; cbn [N.eqb Pos.eqb orb andb].
    - eapply (wk_forget_coreL (fun hk => GzCloseM.gzclose_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
        [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| exact LA|].
      intros r d4 M4. tailL X d d4 M4 (0 + 15) 16.
    - destruct Htie1 as [[Mr Hr]|[Mw Hw]]; rewrite ?Hr, ?Hw, ?Mr, ?Mw.
      + rewrite !Z.eqb_refl. cbn [orb].
        eapply (wk_forget_coreL (fun hk => GzCloseM.gzclose_r_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
          [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| |].
        { apply (wk_lift_at_conv _ _ (fun hk => GzCloseM.gzclose_m hk g)); [exact (wk_gzclose_r _ g _ Mr)| exact LA]. }
        intros r d4 M4. tailL X d d4 M4 (0 + 15) 16.
      + replace (DslZlibS.GZ_W =? DslZlibS.GZ_R) with false by reflexivity.
        replace (GzStateS.GZ_WRITE =? GzStateS.GZ_READ) with false by reflexivity. cbn [orb].
        eapply (ArmKitL.step_mf libinvSD _ _ X 0 d d2); [exact M02| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD (-2) X d' D' L' P')|].
        intros r d3 M3.
        eapply (ArmKitL.step_mf libinvSD _ _ X 0 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD tt X d' D' L' P')|].
        intros u d4 M4. tailL X d d4 M4 0 16.
    - destruct Htie1 as [[Mr Hr]|[Mw Hw]]; rewrite ?Hr, ?Hw, ?Mr, ?Mw.
      + replace (DslZlibS.GZ_R =? DslZlibS.GZ_W) with false by reflexivity.
        replace (GzStateS.GZ_READ =? GzStateS.GZ_WRITE) with false by reflexivity. cbn [orb].
        eapply (ArmKitL.step_mf libinvSD _ _ X 0 d d2); [exact M02| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD (-2) X d' D' L' P')|].
        intros r d3 M3.
        eapply (ArmKitL.step_mf libinvSD _ _ X 0 d d3); [exact M3| intros d' D' L' P'; apply (ArmKitL.ret_mf libinvSD tt X d' D' L' P')|].
        intros u d4 M4. tailL X d d4 M4 0 16.
      + rewrite !Z.eqb_refl. cbn [orb].
        eapply (wk_forget_coreL (fun hk => GzCloseM.gzclose_w_m hk g) _ X 0 15 d d2 ZHooksD.G0 slot g);
          [exact M02| lia| lia| lia| lia| exact Hal| exact Hp2| |].
        { apply (wk_lift_at_conv _ _ (fun hk => GzCloseM.gzclose_m hk g)); [exact (wk_gzclose_w _ g _ Mw)| exact LA]. }
        intros r d4 M4. tailL X d d4 M4 (0 + 15) 16.
  Qed.

  Lemma armLS_46_gen : forall sc, armLSD sc 46%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_46.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 17 d); [exact HX| lia|]. unfold GzPutArmsS.op_gz_putc.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16].
      eapply dspecL_post; [apply (ArmKitL.dsl_u16_mf zstepD ZKD ZKI ZKG libinvSD AM X d1 D1 L1 P1)|].
      intros b d' s mo H. exact H. }
    intros c d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d1 d3 M1 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    unfold GzPutArmsS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Hp3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    eapply (zliftS_hstore_mfL2W (fun hk => GzPut_m.gzputc_m hk g GzPutArmsS.GZ_ADDR_ANY c)
              _ X 0 16 16 d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp3| exact Hwf3|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (put_putc_run g GzPutArmsS.GZ_ADDR_ANY c Hmw) (GzWriteHaveKeepPf.gzputc_run_h g GzPutArmsS.GZ_ADDR_ANY c Hmw))| | |].
    - intros a kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g a kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj1 (proj2 HRa) Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd a)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj1 (proj2 HRa) Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Hp3 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F3). lia.
      + apply gz_bigok_rev_n.
        exact (GzRunBigPf.gzputc_big g GzPutArmsS.GZ_ADDR_ANY c Hmw ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d5); [exact M5| lia|].
      destruct (_ <? 0); cbv; split; discriminate.
  Qed.

  Lemma armLS_49_gen : forall sc, armLSD sc 49%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_49.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 17 d); [exact HX| lia|]. unfold ArmsGz4951S.op_gz_flush.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 9 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros c d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d2); [exact M02| lia| cbv; split; discriminate]).
    assert (Hp2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    eapply (zliftS_hstore_mfL2W (fun hk => GzFlushM.gzflush_m hk g (Z.of_N c - 1))
              _ X 0 16 16 d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M02| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp2| exact Hwf2|
       eapply (wk_runS_mfact _ _ _ _ _ _ (fun a : Z * GzStateS.gzst => GzStateS.gz_have (snd a) = GzStateS.gz_have g)); [apply GzRunFacts.gz_runS_of_runL; apply gzflush_runL_w; exact Hmw| intros gh0 [r0 g0] gh1 E0; exact (GzWriteHaveKeepPf.gzflush_m_h_thm _ _ g _ gh0 r0 g0 gh1 E0)]| | |].
    - intros a kept [[Hperm Hor] Hh] HND. split; [exact Hperm|].
      destruct Hor as [[Wk Mw]| E]; [exact (wk_OI_wokw_g g _ kept HOI Mw Wk Hh Hperm HND)| rewrite E; exact HOI].
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ [[Hperm _] _].
      apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Hp2 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F2). lia.
      + apply gz_bigok_rev_n.
        exact (gzflush_big g _ Hmw ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d5); [exact M5| lia|].
      destruct (_ =? 0); cbv; split; discriminate.
  Qed.

  Lemma zsteps_55 : forall sc, ZSTEPS sc 55%N = @ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

   
  Lemma wk_gzq_handle_slot_t : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@ArmsGzqS.gzq_handle PState bptr)
      (stGv X (fun h d' => (ArmKitP.MP libinvSD 0 d0 d' /\ forall slot n g, h = Some (slot, n, g) ->
                            h_p (nthN slot (d_h d') h_empty) = Some (ZO_gz g) /\ 0 <= n < 2^64) /\ d_t d' = d_t d0)).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d0 K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)]. destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        (eapply resG_stGv; [apply ret_G|]); (split; [split; [exact M1|]| exact Et1]); intros slot' n' g' E; try discriminate E.
      injection E as <- <- <-. split; [exact Ho| exact Hn].
    - eapply resG_stGv; [apply ret_G|]. split; [split; [exact M1|]| exact Et1]. intros slot' n' g' E. discriminate E.
  Qed.

  Lemma wk_gzq_handle_slot_tL : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@ArmsGzqS.gzq_handle PState bptr)
      (stQv X (fun h d' => (ArmKitL.MPL libinvSD 0 d0 d' /\ forall slot n g, h = Some (slot, n, g) ->
                            h_p (nthN slot (d_h d') h_empty) = Some (ZO_gz g) /\ 0 <= n < 2^64) /\ d_t d' = d_t d0)).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d0 K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)]. destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        (eapply resQ_stQv; [apply ret_Q|]); (split; [split; [exact M1|]| exact Et1]); intros slot' n' g' E; try discriminate E.
      injection E as <- <- <-. split; [exact Ho| exact Hn].
    - eapply resQ_stQv; [apply ret_Q|]. split; [split; [exact M1|]| exact Et1]. intros slot' n' g' E. discriminate E.
  Qed.

  Lemma armPS_55_gen : forall sc, armPSD sc 55%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_55.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 5 d); [lia|]. unfold ArmsGzqS.op_gz_direct.
    eapply bind_stGv; [apply (wk_gzq_handle_slot_t X d D L P)|].
    intros h d2 [(M2 & HS) Et2]. destruct h as [[[slot n] g]|].
    - destruct (HS slot n g eq_refl) as [Hp Hn].
      pose proof M2 as (D2 & L2 & F2).
      pose proof (wk_slot_OI d2 slot g L2 Hp) as HOI.
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2; exact (proj1 (Hwf ltac:(lia)))).
      eapply (zliftS_hstore_mf2W (fun hk => GzqM.gzdirect_hm hk g) _ X 0 4 4 d d2 ZHooksD.G0 slot n g);
        [exact M2| lia| lia| lia| exact Hal| exact Hn| exact Hp| exact Hwf2|
         apply GzRunFacts.gz_runS_of_runL; exact (GzDirectRunOI.gzdirect_run_oi g HOI)| | |].
      + intros rr kept (Hperm & HO' & _) HND. split; [exact Hperm| exact (HO' HND)].
      + intros rr es ps (gh' & Erun' & ->) Hev Hl Hnt _ (Hperm & _).
        apply (big_bigok d2 slot g (snd rr) _ ps D2 L2 Hp Hev); [| exact Hperm|].
        * pose proof (ArmKitP.mf_alloc_n _ _ _ F2). lia.
        * apply gz_bigok_rev_n. exact (GzDirectRunOI.gzdirect_big g HOI ZHooksD.G0 (ZHooksS.gs0 d2) rr gh' eq_refl Erun').
      + intros r g1 d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 4) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 4 + 1) 5 d d4); [exact M4| lia| cbv; split; discriminate].
    - apply (ArmKitP.ret_rc_mf libinvSD X 0 5 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma armLS_55_gen : forall sc, armLSD sc 55%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_55.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 5 d); [exact HX| lia|]. unfold ArmsGzqS.op_gz_direct.
    eapply bind_stQv; [apply (wk_gzq_handle_slot_tL X d D L P)|].
    intros h d2 [(M2 & HS) Et2]. destruct h as [[[slot n] g]|].
    - destruct (HS slot n g eq_refl) as [Hp Hn].
      pose proof M2 as (D2 & L2 & F2).
      pose proof (wk_slot_OI d2 slot g L2 Hp) as HOI.
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2; exact (proj1 (Hwf ltac:(lia)))).
      eapply (zliftS_hstore_mfL2W (fun hk => GzqM.gzdirect_hm hk g) _ X 0 4 4 d d2 ZHooksD.G0 slot n g);
        [exact M2| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp| exact Hwf2|
         apply GzRunFacts.gz_runS_of_runL; exact (GzDirectRunOI.gzdirect_run_oi g HOI)| | |].
      + intros rr kept (Hperm & HO' & _) HND. split; [exact Hperm| exact (HO' HND)].
      + intros rr es ps (gh' & Erun' & ->) Hev Hl Hnt _ (Hperm & _).
        apply (big_bigok d2 slot g (snd rr) _ ps D2 L2 Hp Hev); [| exact Hperm|].
        * pose proof (ArmKitL.mfL_alloc_n _ _ _ F2). lia.
        * apply gz_bigok_rev_n. exact (GzDirectRunOI.gzdirect_big g HOI ZHooksD.G0 (ZHooksS.gs0 d2) rr gh' eq_refl Erun').
      + intros r g1 d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 4) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 4 + 1) 5 d d4); [exact M4| lia| cbv; split; discriminate].
    - apply (ArmKitL.ret_rc_mf libinvSD X 0 5 d d2); [exact M2| lia| cbv; split; discriminate].
  Qed.

  Lemma zsteps_48 : forall sc, ZSTEPS sc 48%N = @GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

  Lemma armPS_48_gen : forall sc, armPSD sc 48%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob). rewrite zsteps_48.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 17 d); [lia|]. unfold GzPrintfArmS.op_gz_printf.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 9 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros fmt d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M02) as P2.
    eapply bind_stGv.
    { eapply wk_step_keepP; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u32| apply DinvKeepZ.KB_u32].
      eapply dspecP_post; [apply (ArmKitP.dsl_u32_mf zstepD ZKD ZKI ZKG libinvSD AM X d2 D2 L2 P2)|].
      intros b d' s mo H. exact H. }
    intros a d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3). pose proof (ArmKitP.MP_pc _ _ _ _ M03) as P3.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_cstr_mfv zstepD AM X d3 255 D3 L3 P3)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_cstr| apply DinvKeepZ.KB_cstr]. }
    intros so d4 [(M4 & Hcs) (Eh4 & Eb4 & Et4)].
    pose proof (wk_MP_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
    pose proof M04 as (D4 & L4 & F4). pose proof (ArmKitP.MP_pc _ _ _ _ M04) as P4.
    eapply bind_stGv.
    { eapply wk_step_keepP; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16].
      eapply dspecP_post; [apply (ArmKitP.dsl_u16_mf zstepD ZKD ZKI ZKG libinvSD AM X d4 D4 L4 P4)|].
      intros b d' s mo H. exact H. }
    intros wv d5 [M5 (Eh5 & Eb5 & Et5)].
    pose proof (wk_MP_join 0 0 d d4 d5 M04 M5 ltac:(lia) ltac:(lia)) as M05. cbn [Z.add] in M05.
    pose proof M05 as (D5 & L5 & F5).
    unfold GzPrintfArmS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]).
    destruct so as [cs|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]].
    cbv zeta.
    assert (Hp5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite Eh5, Eh4, Eh3, Eh2; exact Ho).
    assert (Hwf5 : SysState.sys_wf (zt_sys (d_t d5))) by (rewrite Et5, Et4, Et3, Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    pose proof (GzPutDinvS.cstr_bytes cs (Hcs cs eq_refl)) as Hstr.
    set (wc := if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv).
    eapply (zliftS_hstore_mf2W
              (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a (GzPutArmsS.cstr_before_nul cs) wc))
              _ X 0 16 16 d d5 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M05| lia| lia| lia| exact Hal| exact Hn| exact Hp5| exact Hwf5|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (GzPrintfRunPf.gzprintf_run g fmt a _ wc Hmw Hstr) (GzPrintfRunPf.gzprintf_run_h g fmt a _ wc Hmw Hstr))| | |].
    - intros rr kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g rr kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj2 HRa Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros rr es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd rr)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj2 HRa Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d5 slot g (snd rr) _ ps D5 L5 Hp5 Hev); [| exact Hperm|].
      + pose proof (ArmKitP.mf_alloc_n _ _ _ F5). lia.
      + apply gz_bigok_rev_n.
        exact (GzPrintfBig.gzprintf_big g fmt a _ wc Hmw Hstr ZHooksD.G0 (ZHooksS.gs0 d5) rr gh' eq_refl Erun').
    - intros r g1 d6 M6. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d6); [exact M6| lia| lia|].
      intros d7 M7. apply (ArmKitP.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d7); [exact M7| lia|].
      destruct (_ <=? 0); cbv; split; discriminate.
  Qed.

  Lemma armLS_48_gen : forall sc, armLSD sc 48%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L (P & Hal & Hob) HX. rewrite zsteps_48.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 17 d); [exact HX| lia|]. unfold GzPrintfArmS.op_gz_printf.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 9 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros fmt d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M02) as P2.
    eapply bind_stQv.
    { eapply wk_step_keepL; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u32| apply DinvKeepZ.KB_u32].
      eapply dspecL_post; [apply (ArmKitL.dsl_u32_mf zstepD ZKD ZKI ZKG libinvSD AM X d2 D2 L2 P2)|].
      intros b d' s mo H. exact H. }
    intros a d3 [M3 (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3). pose proof (ArmKitL.MPL_pc _ _ _ _ M03) as P3.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_cstr_mfvL zstepD AM X d3 255 D3 L3 P3)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_cstr| apply DinvKeepZ.KB_cstr]. }
    intros so d4 [(M4 & Hcs) (Eh4 & Eb4 & Et4)].
    pose proof (wk_MPL_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
    pose proof M04 as (D4 & L4 & F4). pose proof (ArmKitL.MPL_pc _ _ _ _ M04) as P4.
    eapply bind_stQv.
    { eapply wk_step_keepL; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16].
      eapply dspecL_post; [apply (ArmKitL.dsl_u16_mf zstepD ZKD ZKI ZKG libinvSD AM X d4 D4 L4 P4)|].
      intros b d' s mo H. exact H. }
    intros wv d5 [M5 (Eh5 & Eb5 & Et5)].
    pose proof (wk_MPL_join 0 0 d d4 d5 M04 M5 ltac:(lia) ltac:(lia)) as M05. cbn [Z.add] in M05.
    pose proof M05 as (D5 & L5 & F5).
    unfold GzPrintfArmS.gz_of.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]).
    destruct so as [cs|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 17 d d5); [exact M05| lia| cbv; split; discriminate]].
    cbv zeta.
    assert (Hp5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite Eh5, Eh4, Eh3, Eh2; exact Ho).
    assert (Hwf5 : SysState.sys_wf (zt_sys (d_t d5))) by (rewrite Et5, Et4, Et3, Et2, Et1; exact (proj1 (Hwf ltac:(lia)))).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (Hmw : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply wk_wokw_of_OI; exact HOI).
    pose proof (GzPutDinvS.cstr_bytes cs (Hcs cs eq_refl)) as Hstr.
    set (wc := if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv).
    eapply (zliftS_hstore_mfL2W
              (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a (GzPutArmsS.cstr_before_nul cs) wc))
              _ X 0 16 16 d d5 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M05| lia| lia| lia| lia| exact Hal| exact Hn| exact Hp5| exact Hwf5|
       exact (wk_runS_conjS _ _ _ _ _ _ _ (GzPrintfRunPf.gzprintf_run g fmt a _ wc Hmw Hstr) (GzPrintfRunPf.gzprintf_run_h g fmt a _ wc Hmw Hstr))| | |].
    - intros rr kept [HRa Hh] HND. destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw].
      + exact (wk_OI_wrel_g g rr kept HOI Mw (proj1 HRa Mw) Hh HND).
      + destruct (proj2 HRa Mw) as [-> Hperm]. split; [exact Hperm| exact HOI].
    - intros rr es ps (gh' & Erun' & ->) Hev Hl Hnt _ [HRa _].
      assert (Hperm : Permutation (GzStateS.gz_blks (snd rr)) (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh')))).
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Mw|Mw];
          [exact (proj1 (proj2 (proj1 HRa Mw)))| destruct (proj2 HRa Mw) as [-> Hp']; exact Hp']. }
      apply (big_bigok d5 slot g (snd rr) _ ps D5 L5 Hp5 Hev); [| exact Hperm|].
      + pose proof (ArmKitL.mfL_alloc_n _ _ _ F5). lia.
      + apply gz_bigok_rev_n.
        exact (GzPrintfBig.gzprintf_big g fmt a _ wc Hmw Hstr ZHooksD.G0 (ZHooksS.gs0 d5) rr gh' eq_refl Erun').
    - intros r g1 d6 M6. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X (0 + 16) d d6); [exact M6| lia| lia|].
      intros d7 M7. apply (ArmKitL.ret_rc_mf libinvSD X (0 + 16 + 1) 17 d d7); [exact M7| lia|].
      destruct (_ <=? 0); cbv; split; discriminate.
  Qed.

   
  

   
  Lemma zsteps_50 : forall sc, ZSTEPS sc 50%N = @ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof using. intros sc. reflexivity. Qed.

   
  Lemma wk_u16_mfv : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 PState bptr zt zobj)
      (stGv X (fun m d' => 0 <= m < 65536 /\ ArmKitP.MP libinvSD 0 d0 d')).
  Proof using AM.
    intros X d0 Hd Hl Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16.
    eapply bind_stGv; [apply (ArmKitP.dsl_u8_mfv zstepD ZKD ZKI ZKG libinvSD AM X d0 Hd Hl Hpc)|].
    intros a d1 (Ha & M1). pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv; [apply (ArmKitP.dsl_u8_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 D1 L1 P1)|].
    intros b d2 (Hb & M2).
    eapply resG_stGv; [apply ret_G|]. split; [lia|].
    exact (wk_MP_join 0 0 d0 d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
  Qed.
  Lemma wk_u16_mfvL : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 PState bptr zt zobj)
      (stQv X (fun m d' => 0 <= m < 65536 /\ ArmKitL.MPL libinvSD 0 d0 d')).
  Proof using AM.
    intros X d0 Hd Hl Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16.
    eapply bind_stQv; [apply (ArmKitL.dsl_u8_mfv zstepD ZKD ZKI ZKG libinvSD AM X d0 Hd Hl Hpc)|].
    intros a d1 (Ha & M1). pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv; [apply (ArmKitL.dsl_u8_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 D1 L1 P1)|].
    intros b d2 (Hb & M2).
    eapply resQ_stQv; [apply ret_Q|]. split; [lia|].
    exact (wk_MPL_join 0 0 d0 d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
  Qed.

   
  Lemma seek_off_lt_ru : forall hn whence offsel mag tell, 0 <= mag < 65536 ->
    ArmsGz4951S.gz_seek_off hn whence offsel mag tell < 2 ^ 63.
  Proof using.
    intros hn whence offsel mag tell Hm.
    destruct (GzRunsKeepD.seek_off_cases_ru hn whence offsel mag tell ltac:(lia)) as [C|[C|(C & _ & _)]];
      [| rewrite C; unfold ArmsGz4951S.LLONG_MIN, GzSeekM.GZ_OFF_MAX| rewrite C; unfold ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX];
      pw_lia50.
  Qed.

  Lemma armPS_50_gen : forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPSDB sc 50%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L Bn (P & Hal & Hob). rewrite zsteps_50.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkP_specP X 1 d); [lia|]. unfold ArmsGz4951S.op_gz_seek.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 4 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros wh d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof M2 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M2) as P2.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d2 6 D2 L2 P2)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros offsel d3 [(_ & M3) (Eh3 & Eb3 & Et3)].
    pose proof M3 as (D3 & L3 & F3). pose proof (ArmKitP.MP_pc _ _ _ _ M3) as P3.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_u16_mfv X d3 D3 L3 P3)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16]. }
    intros mag d4 [(Hmag & M4) (Eh4 & Eb4 & Et4)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof (wk_MP_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof (wk_MP_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
    pose proof M04 as (D4 & L4 & F4).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d4); [exact M04| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvSD X 0 1 d d4); [exact M04| lia| cbv; split; discriminate]).
    assert (Hp4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite Eh4, Eh3, Eh2; exact Ho).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
     
    assert (HB : GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g).
    { intros Mr. apply (Bn slot g); [rewrite <- Eh1; exact Ho| exact Mr]. }
    eapply (zliftS_hstore_mf2 (fun hk => GzSeekM.gzseek_m hk g
                                 (ArmsGz4951S.gz_seek_off (h_n (nthN slot (d_h d1) h_empty)) (Z.of_N wh) offsel mag (GzqS.gztell_m g))
                                 (Z.of_N wh))
              _ X 0 0 0 d d4 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g
              (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))));
      [exact M04| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Hp4| | | |].
    + apply gzseek_run_nowfB; [exact HOI| exact HB| apply seek_off_lt_ru; exact Hmag].
    + intros a kept H _. exact H.
    + intros a es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d4 slot g (snd a) es ps L4 Hp4); [lia| exact Hperm].
    + intros r g1 d5 M5. replace (0 + 0) with 0 in M5 by reflexivity. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d5); [exact M5| lia| lia|].
      intros d6 M6. apply (ArmKitP.ret_rc_mf libinvSD X 1 1 d d6); [exact M6| lia|]. destruct (r <? 0); cbv; split; discriminate.
  Qed.

  Lemma armLS_50_gen : forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLSDB sc 50%N.
  Proof using AM.
    intros sc d X Hk Hne Hfs Hwf _ D L Bn (P & Hal & Hob) HX. rewrite zsteps_50.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkL_specL X 1 d); [exact HX| lia|]. unfold ArmsGz4951S.op_gz_seek.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget| apply DinvKeepS.KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 4 D1 L1 P1)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros wh d2 [(_ & M2) (Eh2 & Eb2 & Et2)].
    pose proof M2 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M2) as P2.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvSD AM X d2 6 D2 L2 P2)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice| apply DinvKeepS.KB_choice]. }
    intros offsel d3 [(_ & M3) (Eh3 & Eb3 & Et3)].
    pose proof M3 as (D3 & L3 & F3). pose proof (ArmKitL.MPL_pc _ _ _ _ M3) as P3.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_u16_mfvL X d3 D3 L3 P3)|
                             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_u16| apply DinvKeepS.KB_u16]. }
    intros mag d4 [(Hmag & M4) (Eh4 & Eb4 & Et4)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof (wk_MPL_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof (wk_MPL_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
    pose proof M04 as (D4 & L4 & F4).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d4); [exact M04| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvSD X 0 1 d d4); [exact M04| lia| cbv; split; discriminate]).
    assert (Hp4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite Eh4, Eh3, Eh2; exact Ho).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    assert (HB : GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g).
    { intros Mr. apply (Bn slot g); [rewrite <- Eh1; exact Ho| exact Mr]. }
    eapply (zliftS_hstore_mfL2 (fun hk => GzSeekM.gzseek_m hk g
                                  (ArmsGz4951S.gz_seek_off (h_n (nthN slot (d_h d1) h_empty)) (Z.of_N wh) offsel mag (GzqS.gztell_m g))
                                  (Z.of_N wh))
              _ X 0 0 0 d d4 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g
              (fun res kept => Permutation (GzStateS.gz_blks (snd res)) kept /\ OIdef.OI_D (ZO_gz (snd res))));
      [exact M04| lia| lia| lia| unfold ARM_TICKS_MAX; lia| exact Hal| exact Hn| exact Hp4| | | |].
    + apply gzseek_run_nowfB; [exact HOI| exact HB| apply seek_off_lt_ru; exact Hmag].
    + intros a kept H _. exact H.
    + intros a es ps _ _ _ Hnt _ [Hperm _]. apply (wk_big_notick d4 slot g (snd a) es ps L4 Hp4); [lia| exact Hperm].
    + intros r g1 d5 M5. replace (0 + 0) with 0 in M5 by reflexivity. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvSD AM _ X 0 d d5); [exact M5| lia| lia|].
      intros d6 M6. apply (ArmKitL.ret_rc_mf libinvSD X 1 1 d d6); [exact M6| lia|]. destruct (r <? 0); cbv; split; discriminate.
  Qed.

End Arms.

 
 
 
Theorem armPS_44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 44%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 44%N (armPS_44_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 44%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 44%N (armLS_44_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_45 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 45%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 45%N (armPS_45_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_45 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 45%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 45%N (armLS_45_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_46 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 46%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 46%N (armPS_46_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_46 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 46%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 46%N (armLS_46_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 47%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 47%N (armPS_47_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 47%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 47%N (armLS_47_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_48 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 48%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 48%N (armPS_48_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_48 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 48%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 48%N (armLS_48_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 49%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 49%N (armPS_49_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 49%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 49%N (armLS_49_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_50 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 50%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eruB sc 50%N (armPS_50_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_50 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 50%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eruB sc 50%N (armLS_50_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_51 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 51%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 51%N (armPS_51_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_51 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 51%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 51%N (armLS_51_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_52 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 52%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 52%N (armPS_52_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_52 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 52%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 52%N (armLS_52_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 53%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 53%N (armPS_53_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 53%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 53%N (armLS_53_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_54 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 54%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 54%N (armPS_54_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_54 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 54%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 54%N (armLS_54_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_55 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 55%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 55%N (armPS_55_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_55 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 55%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 55%N (armLS_55_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_56 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 56%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 56%N (armPS_56_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_56 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 56%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 56%N (armLS_56_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_57 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 57%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 57%N (armPS_57_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armLS_57 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 57%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 57%N (armLS_57_gen ZDUMMYD (AM0D GZ) sc)). Qed.
Theorem armPS_58 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armPS sc 58%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 58%N (armPS_58_gen ZDUMMYD (AM0D GZ) GZ sc)). Qed.
Theorem armLS_58 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc : Z, armLS sc 58%N.
Proof. intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 58%N (armLS_58_gen ZDUMMYD (AM0D GZ) GZ sc)). Qed.
