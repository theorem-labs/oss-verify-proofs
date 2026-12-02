(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
  GzReadRun GzReadRunL GzReadDecompB GzReadRunPf GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS GzReadReadWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

Section GzreadW.
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
  Hypothesis PDS : GzReadRun.gz_fetch_runPdS_stmt.
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  Lemma gzread_runW_gen : forall g f len, 0 <= len -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (GzReadRun.rrelW g).
  Proof using PDL PDS DUL DUS.
    intros g f len LR HR HW. unfold GzReadM.gzread_m.
    assert (HI : GzReadSkipWS.INVW g) by exact (conj HR HW).
    destruct (negb (gz_mode g =? GZ_READ)).
    - apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
    - destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 9) (j2 := 9)
          (R1 := fun g0 kept => Permutation (gz_blks g0) kept /\ GzReadSkipWS.INVW g0 /\ gz_self g0 = gz_self g);
          [lia | lia | lia | |].
        * destruct (negb (gz_again g =? 0)).
          -- eapply GzRunFacts.gz_runL_weaken;
               [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipWS.INVW_msgok g HI) | apply Permutation_refl]];
               [lia | lia |].
             intros g0 kept [P ->].
             destruct (GzReadRunPf.error_m_fields g Z_OK None None) as (S0 & _).
             split; [exact P|]. split; [apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity] | exact S0].
          -- apply GzRunFacts.gz_runL_ret; [lia | lia |].
             split; [apply Permutation_refl|]. split; [exact HI | reflexivity].
        * intros g0 kept [P0 [HI0 S0]]. cbv beta.
          destruct (2147483648 <=? len) eqn:EL2.
          -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0)
               (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ gz_self g1 = gz_self g);
               [lia | lia | lia | |].
             ++ destruct (negb (GzReadM.gz_serious g0)).
                ** eapply GzRunFacts.gz_runL_weaken; [| | | apply GzErrorRun.gz_error_runL]; [lia | lia | | | |].
                   --- intros g1 kept' [P1 [alloc ->]].
                       destruct (GzReadRunPf.error_m_fields g0 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_too_long) alloc)
                         as (S1 & _).
                       split; [exact P1|].
                       split; [apply GzReadReadWS.rdl_INVW_error; [exact HI0 | cbn; repeat first [left; reflexivity | right]]|].
                       rewrite S1. exact S0.
                   --- exact (GzReadSkipWS.INVW_msgok g0 HI0).
                   --- exact P0.
                   --- intros s Es b. injection Es as <-.
                       apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g0 HI0)|].
                       apply Nat.leb_le. reflexivity.
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact P0|]. split; [exact HI0 | exact S0].
             ++ intros g1 kept' [P1 [[RH1 W1] S1]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                split; [split; [exact RH1 | split; [exact P1 | exact S1]] | exact W1].
          -- destruct HI0 as [RH0 W0]. apply Z.leb_gt in EL2.
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 1) (j2 := 1) (R1 := GzReadRun.rrelW g0);
               [lia | lia | lia | |].
             ++ eapply GzRunFacts.gz_runL_perm;
                  [exact P0 | | exact (GzReadReadWS.gz_read_runW_of PDL PDS DUL DUS g0 f len ltac:(lia) RH0 W0)].
                intros a k k' Pk [[HA [Pa Sa]] Wa].
                split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa].
             ++ intros [bytes g1] kept1 [[RH1 [P1 S1]] W1]. cbn [fst snd] in *. cbv beta iota.
                assert (HI1 : GzReadSkipWS.INVW g1) by exact (conj RH1 W1).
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
                           *** apply GzErrorRun.gz_error_runL; [exact (GzReadSkipWS.INVW_msgok g1 HI1) | exact P1 |].
                               intros s Es b. injection Es as <-.
                               apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g1 HI1)|].
                               apply GzReadRunPf.strerror_short.
                           *** intros g2 kept3 [P2 [alloc ->]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                               destruct (GzReadRunPf.error_m_fields g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc)
                                 as (S2 & _).
                               destruct (GzReadReadWS.rdl_INVW_error g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc HI1
                                           ltac:(cbn; repeat first [left; reflexivity | right])) as [RH2 W2].
                               split; [split; [exact RH2 | split; [exact P2 | rewrite S2; exact S1']] | exact W2].
                       +++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                           split; [split; [exact RH1 | split; [exact P1 | exact S1']] | exact W1].
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |].
                   split; [split; [exact RH1 | split; [exact P1 | exact S1']] | exact W1].
  Qed.

   
  Theorem gzread_runW_of : GzReadRun.gzread_runW_stmt.
  Proof using PDL PDS DUL DUS.
    intros g f len LR HR HW. exact (gzread_runW_gen g f len (proj1 LR) HR HW).
  Qed.

   
  Hypothesis BR : forall g, OIdef.WQ g -> OIdef.GzUI g -> OIdef.GzWB g -> GzReadRun.gz_rdW g.

  Theorem gzread_run_of : GzRdRun39.gzread_run_stmt.
  Proof using PDL PDS DUL DUS BR.
    intros g len [OK RD] L0. exists 9. unfold GzRdRun39.GZREAD_RUN_TICKS.
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM.
      destruct OK as (ND & [[_ RH] | [WM _]] & SZ & MO); [| rewrite EM in WM; discriminate WM].
      destruct (RD EM) as (WQ & UI & WB).
      pose proof (BR g WQ UI WB) as W.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | exact (GzReadRunW2PfS.gzread_runW2_gen PDL PDS DUL DUS g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len L0
                        (conj RH MO) W)]; [lia | lia |].
      intros r kept [[[RH1 MO1] [P1 _]] _]. split; [exact P1|]. intros NDk.
      split; [exact (Permutation_NoDup (Permutation_sym P1) NDk)|].
      pose proof RH1 as (M1 & _ & B1 & _).
      split; [left; split; [exact M1 | exact RH1]|].
      split; [intros S0; destruct B1 as [(_ & I0 & O0) | (Sp & _)]; [split; [exact I0 | exact O0] | lia] | exact MO1].
    - unfold GzReadM.gzread_m. rewrite EM. cbn [negb].
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [apply Permutation_refl | intros _; exact OK].
  Qed.
End GzreadW.
