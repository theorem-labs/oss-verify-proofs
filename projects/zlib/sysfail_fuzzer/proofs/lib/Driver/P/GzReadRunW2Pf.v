(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
  GzReadRun GzReadRunL GzReadDecompB GzReadRunPf GzReadRunPd GzReadRunW2 GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation INVW := GzReadSkipW.INVW.

Section SkipW2.
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.

   
  Theorem gz_skip_runW2_of_PdL : GzReadRunW2.gz_skip_runW2_stmt.
  Proof using PDL.
    intros g f sf HR HW.
    pose proof (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
                  GzReadRunL.gz_psiL INVW (GzReadSkipW.fetch_inst PDL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
                  GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg GzReadSkipW.psiL_eofmsg
                  GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err sf g (conj HR HW)) as H.
    pose proof (GzReadSkipW.psiL_range g) as PR.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact H]; [lia | lia |].
    intros r kept ([RH RW] & P & S). exact (conj (conj RH (conj P S)) RW).
  Qed.

   
  Theorem gz_skip_runWd2_of_PdL : forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runLd (GzReadLoopDS.nsk GzReadRunL.gz_psiL g) (GzReadRunL.gz_psiL g + 1) ZHooksD.G0
      (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
      (gz_blks g) (GzReadRun.rrelI INVW g).
  Proof using PDL.
    intros g f sf HR HW.
    exact (GzReadLoopDS.gz_skip_loop_runLd (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
             GzReadRunL.gz_psiL INVW (GzReadSkipW.fetch_inst PDL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
             GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof
             GzReadSkipW.INVW_eof_err GzReadSkipW.psiL_ge0 GzReadSkipW.psiL_eofres GzReadSkipW.psiL_eof_err sf g
             (conj HR HW)).
  Qed.
End SkipW2.

Section ReadW2.
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
  Hypothesis PDS : GzReadRun.gz_fetch_runPdS_stmt.
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  Theorem gz_read_runW2_of : GzReadRunW2.gz_read_runW2_stmt.
  Proof using PDL PDS DUL DUS.
    intros g f sf len LR HR HW. unfold GzReadM.gz_read_m.
    destruct (len =? 0) eqn:EL.
    - apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
    - apply Z.eqb_neq in EL. assert (LP : 0 < len) by lia.
      destruct (gz_skip g =? 0) eqn:EK.
      +  
        pose proof (GzReadReadW.rdl_Lr_le7 g) as L7.
        eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun r kept => r = (0, g) /\ kept = gz_blks g);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros r0 kept [-> ->]. cbv beta iota.
        replace (0 =? -1) with false by reflexivity.
        eapply GzReadRunPf.gz_runL_bindN with (n1 := GzReadReadW.Lr g) (j1 := GzReadReadW.Lr g) (n2 := 0) (j2 := 0);
          [lia | lia | lia | apply (GzReadReadW.gz_read_loop_runW PDL PDS DUL DUS); [exact LP | exact (conj HR HW)] |].
        intros [bytes g1] kept (HI1 & P1 & S1). cbv beta iota zeta.
        destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0))).
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          destruct (GzReadReadW.rdl_INVW_past1 g1 HI1) as [RH2 W2].
          split; [split; [exact RH2 | split; [exact P1 | exact S1]] | exact W2].
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          destruct HI1 as [RH1 W1]. split; [split; [exact RH1 | split; [exact P1 | exact S1]] | exact W1].
      +  
        pose proof (GzReadSkipW.psiL_range g) as PR.
        apply (GzReadLoopDS.lpd_runL_repeak 8 (GzReadRunL.gz_psiL g + 1 + 8)). apply GzReadReadW.rdl_runL_of_runLd.
        eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadLoopDS.nsk GzReadRunL.gz_psiL g) (fun _ => 8)
                  (GzReadRunL.gz_psiL g + 1) 8); [lia | exact (gz_skip_runWd2_of_PdL PDL g f sf HR HW) |].
        intros [rc0 g0] kept (HI0 & P0 & S0). cbn [fst snd] in *. cbv beta iota.
        pose proof (GzReadSkipW.psiL_range g0) as PR0.
        destruct (rc0 =? -1) eqn:ER.
        * apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadLoopDS.nsk; cbn [fst]; rewrite ER; lia | lia |].
          destruct HI0 as [RH0 W0]. split; [split; [exact RH0 | split; [exact P0 | exact S0]] | exact W0].
        * pose proof (GzReadReadW.rdl_Lr_le g0) as L0. pose proof (GzReadLoopDS.eofc_range g0) as EC0.
          assert (NS : GzReadLoopDS.nsk GzReadRunL.gz_psiL g (rc0, g0)
                       = GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL g0 + GzReadLoopDS.eofc g0)
            by (unfold GzReadLoopDS.nsk; cbn [fst snd]; rewrite ER; reflexivity).
          apply GzRunFacts.gz_runLd_of_runL.
          eapply GzReadRunPf.gz_runL_bindN with (n1 := GzReadReadW.Lr g0) (j1 := GzReadReadW.Lr g0) (n2 := 0) (j2 := 0);
            [lia | lia | lia | |].
          -- eapply GzRunFacts.gz_runL_perm;
               [exact P0 | intros a k k' Pk HR'; exact (GzReadLoopDS.rrelI_perm INVW g0 a k k' Pk HR') |].
             apply (GzReadReadW.gz_read_loop_runW PDL PDS DUL DUS); [exact LP | exact HI0].
          -- intros [bytes g1] kept' (HI1 & P1 & S1). cbv beta iota zeta.
             assert (S2 : gz_self g1 = gz_self g) by (rewrite S1; exact S0).
             destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0))).
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct (GzReadReadW.rdl_INVW_past1 g1 HI1) as [RH2 W2].
                split; [split; [exact RH2 | split; [exact P1 | exact S2]] | exact W2].
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct HI1 as [RH1 W1]. split; [split; [exact RH1 | split; [exact P1 | exact S2]] | exact W1].
  Qed.

   
  Lemma gzread_runW2_gen : forall g f sf len, 0 <= len -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
      (gz_blks g) (GzReadRun.rrelW g).
  Proof using PDL PDS DUL DUS.
    intros g f sf len LR HR HW. unfold GzReadM.gzread_m.
    assert (HI : INVW g) by exact (conj HR HW).
    destruct (negb (gz_mode g =? GZ_READ)).
    - apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
    - destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 9) (j2 := 9)
          (R1 := fun g0 kept => Permutation (gz_blks g0) kept /\ INVW g0 /\ gz_self g0 = gz_self g);
          [lia | lia | lia | |].
        * destruct (negb (gz_again g =? 0)).
          -- eapply GzRunFacts.gz_runL_weaken;
               [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipW.INVW_msgok g HI) | apply Permutation_refl]];
               [lia | lia |].
             intros g0 kept [P ->].
             destruct (GzReadRunPf.error_m_fields g Z_OK None None) as (S0 & _).
             split; [exact P|]. split; [apply GzReadReadW.rdl_INVW_error; [exact HI | cbn; left; reflexivity] | exact S0].
          -- apply GzRunFacts.gz_runL_ret; [lia | lia |].
             split; [apply Permutation_refl|]. split; [exact HI | reflexivity].
        * intros g0 kept [P0 [HI0 S0]]. cbv beta.
          destruct (2147483648 <=? len) eqn:EL2.
          -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0)
               (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1 /\ gz_self g1 = gz_self g);
               [lia | lia | lia | |].
             ++ destruct (negb (GzReadM.gz_serious g0)).
                ** eapply GzRunFacts.gz_runL_weaken; [| | | apply GzErrorRun.gz_error_runL]; [lia | lia | | | |].
                   --- intros g1 kept' [P1 [alloc ->]].
                       destruct (GzReadRunPf.error_m_fields g0 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_too_long) alloc)
                         as (S1 & _).
                       split; [exact P1|].
                       split; [apply GzReadReadW.rdl_INVW_error; [exact HI0 | cbn; repeat first [left; reflexivity | right]]|].
                       rewrite S1. exact S0.
                   --- exact (GzReadSkipW.INVW_msgok g0 HI0).
                   --- exact P0.
                   --- intros s Es b. injection Es as <-.
                       apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g0 HI0)|].
                       apply Nat.leb_le. reflexivity.
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact P0|]. split; [exact HI0 | exact S0].
             ++ intros g1 kept' [P1 [[RH1 W1] S1]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                split; [split; [exact RH1 | split; [exact P1 | exact S1]] | exact W1].
          -- destruct HI0 as [RH0 W0]. apply Z.leb_gt in EL2.
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 1) (j2 := 1) (R1 := GzReadRun.rrelW g0);
               [lia | lia | lia | |].
             ++ eapply GzRunFacts.gz_runL_perm;
                  [exact P0 | | exact (gz_read_runW2_of g0 f sf len ltac:(lia) RH0 W0)].
                intros a k k' Pk [[HA [Pa Sa]] Wa].
                split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa].
             ++ intros [bytes g1] kept1 [[RH1 [P1 S1]] W1]. cbn [fst snd] in *. cbv beta iota.
                assert (HI1 : INVW g1) by exact (conj RH1 W1).
                assert (S1' : gz_self g1 = gz_self g) by (rewrite S1; exact S0).
                destruct (length bytes =? 0)%nat.
                ** destruct (GzReadM.gz_serious g1).
                   --- apply GzRunFacts.gz_runL_ret; [lia | lia |].
                       split; [split; [exact RH1 | split; [exact P1 | exact S1']] | exact W1].
                   --- destruct (negb (gz_again g1 =? 0)).
                       +++ eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
                             (R1 := fun _ kept => kept = kept1); [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
                           intros e kept2 E. cbv beta in E. subst kept2.
                           eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                           *** apply GzErrorRun.gz_error_runL; [exact (GzReadSkipW.INVW_msgok g1 HI1) | exact P1 |].
                               intros s Es b. injection Es as <-.
                               apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g1 HI1)|].
                               apply GzReadRunPf.strerror_short.
                           *** intros g2 kept3 [P2 [alloc ->]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                               destruct (GzReadRunPf.error_m_fields g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc)
                                 as (S2 & _).
                               destruct (GzReadReadW.rdl_INVW_error g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc HI1
                                           ltac:(cbn; repeat first [left; reflexivity | right])) as [RH2 W2].
                               split; [split; [exact RH2 | split; [exact P2 | rewrite S2; exact S1']] | exact W2].
                       +++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                           split; [split; [exact RH1 | split; [exact P1 | exact S1']] | exact W1].
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |].
                   split; [split; [exact RH1 | split; [exact P1 | exact S1']] | exact W1].
  Qed.

  Theorem gzread_runW2_of : GzReadRunW2.gzread_runW2_stmt.
  Proof using PDL PDS DUL DUS.
    intros g f sf len LR HR HW. exact (gzread_runW2_gen g f sf len (proj1 LR) HR HW).
  Qed.
End ReadW2.

 
Lemma gz_skip_runW2 : GzReadRunW2.gz_skip_runW2_stmt.
Proof. exact (gz_skip_runW2_of_PdL GzReadRunPd.gz_fetch_runPdL). Qed.

Lemma gz_read_runW2 : GzReadDecompB.gz_decomp_user_runPdL_stmtB -> GzReadDecompB.gz_decomp_user_runPdS_stmtB ->
  GzReadRunW2.gz_read_runW2_stmt.
Proof. intros DUL DUS. exact (gz_read_runW2_of GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS DUL DUS). Qed.

Lemma gzread_runW2 : GzReadDecompB.gz_decomp_user_runPdL_stmtB -> GzReadDecompB.gz_decomp_user_runPdS_stmtB ->
  GzReadRunW2.gzread_runW2_stmt.
Proof. intros DUL DUS. exact (gzread_runW2_of GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS DUL DUS). Qed.

 
Lemma gz_read_runW2C : GzReadRunW2.gz_read_runW2_stmt.
Proof. exact (gz_read_runW2 GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B). Qed.

Lemma gzread_runW2C : GzReadRunW2.gzread_runW2_stmt.
Proof. exact (gzread_runW2 GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B). Qed.
