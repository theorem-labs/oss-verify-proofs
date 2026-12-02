(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
  GzRdOpsM GzCloseRunS GzReadRun GzReadRunL GzReadDecompB GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS GzReadReadWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzReadRunW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma rdw_blks_map_out : forall f g, gz_blks (GzRdOpsM.gz_map_out f g) = gz_blks g.
Proof. intros f g. unfold GzRdOpsM.gz_map_out, gz_blks. destruct (gz_out g) as [[b o]|]; reflexivity. Qed.

Lemma rdw_blks_push_empty : forall c g, gz_blks (GzRdOpsM.gz_push_empty c g) = gz_blks g.
Proof.
  intros c g. unfold GzRdOpsM.gz_push_empty, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out, gz_blks.
  destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.

Lemma rdw_blks_push : forall c g, gz_blks (GzRdOpsM.gz_push c g) = gz_blks g.
Proof.
  intros c g. unfold GzRdOpsM.gz_push, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out, gz_blks.
  destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.

Lemma rdw_blks_slide : forall g, gz_blks (GzRdOpsM.gz_slide g) = gz_blks g.
Proof.
  intros g. unfold GzRdOpsM.gz_slide, GzRdOpsM.gz_map_out, gz_blks. destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.

Section GetcK.
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
  Hypothesis PDS : GzReadRun.gz_fetch_runPdS_stmt.
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.
   
  Hypothesis BR : forall g, OIdef.WQ g -> OIdef.GzUI g -> OIdef.GzWB g -> GzReadRun.gz_rdW g.

  Theorem gzgetc_runK_of : GzRdRunW.gzgetc_runK_stmt.
  Proof using PDL PDS DUL DUS BR.
    intros g [OK RD]. exists 9. unfold GzRdDinvS.GZGETC_RUN_TICKS, GzRdOpsM.gzgetc_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct OK as (_ & [[_ RH] | [WM _]] & _ & MO); [| rewrite EM in WM; discriminate WM].
      destruct (RD EM) as (WQ & UI & WB).
      pose proof (BR g WQ UI WB) as W.
      assert (HI : GzReadSkipWS.INVW g) by exact (conj (conj RH MO) W).
      destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1); [lia | lia | lia | |].
        * unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
          -- eapply GzRunFacts.gz_runL_weaken;
               [| | | apply GzErrorRun.gz_error_none_runL; [exact MO | apply Permutation_refl]]; [lia | lia |].
             intros g1 kept [P ->].
             split; [exact P | apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity]].
          -- apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]].
        * intros g1 kept [P HI1]. cbv beta.
          destruct (negb (gz_have g1 =? 0)).
          -- apply GzRunFacts.gz_runL_ret; [lia | lia | exact P].
          -- destruct HI1 as [RH1 W1].
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 0) (j2 := 0)
               (R1 := GzReadRun.rrelW g1); [lia | lia | lia | |].
             ++ eapply GzRunFacts.gz_runL_perm;
                  [exact P | | exact (GzReadRunW2PfS.gz_read_runW2_of PDL PDS DUL DUS g1 GzReadM.GZ_RD_FUEL
                                        (GzRdSFuel.GZ_RD_SFUEL g) 1 ltac:(lia) RH1 W1)].
                intros a k k' Pk [[HA [Pa Sa]] Wa].
                split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa].
             ++ intros r kept' [[_ [Pr _]] _].
                destruct (fst r) as [|b rest]; apply GzRunFacts.gz_runL_ret; [lia | lia | exact Pr | lia | lia | exact Pr].
  Qed.

   
  Theorem gzfread_runK_of : GzRdRunW.gzfread_runK_stmt.
  Proof using PDL PDS DUL DUS BR.
    intros g size nitems [OK RD] SZ NI. exists 9. unfold GzRdDinvS.GZFREAD_RUN_TICKS, GzRdOpsM.gzfread_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct OK as (_ & [[_ RH] | [WM _]] & _ & MO); [| rewrite EM in WM; discriminate WM].
      destruct (RD EM) as (WQ & UI & WB).
      pose proof (BR g WQ UI WB) as W.
      assert (HI : GzReadSkipWS.INVW g) by exact (conj (conj RH MO) W).
      destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1); [lia | lia | lia | |].
        * unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
          -- eapply GzRunFacts.gz_runL_weaken;
               [| | | apply GzErrorRun.gz_error_none_runL; [exact MO | apply Permutation_refl]]; [lia | lia |].
             intros g1 kept [P ->].
             split; [exact P | apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity]].
          -- apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]].
        * intros g1 kept [P HI1]. cbv beta.
          destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)) eqn:EO.
          -- destruct (GzReadM.gz_serious g1).
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia | exact P].
             ++ eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                ** apply GzErrorRun.gz_error_runL; [exact (GzReadSkipWS.INVW_msgok g1 HI1) | exact P |].
                   intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g1 HI1)|].
                   apply Nat.leb_le. reflexivity.
                ** intros g2 kept' [P2 _]. apply GzRunFacts.gz_runL_ret; [lia | lia | exact P2].
          -- destruct (size * nitems =? 0) eqn:EZ.
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia | exact P].
             ++ apply Z.eqb_neq in EZ.
                assert (LEN : 0 <= size * nitems < 2 ^ 64).
                { apply andb_false_iff in EO as [EO|EO].
                  - apply negb_false_iff, Z.eqb_eq in EO. subst size. lia.
                  - apply Z.leb_gt in EO. lia. }
                destruct HI1 as [RH1 W1].
                eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 0) (j2 := 0)
                  (R1 := GzReadRun.rrelW g1); [lia | lia | lia | |].
                ** eapply GzRunFacts.gz_runL_perm;
                     [exact P | | exact (GzReadRunW2PfS.gz_read_runW2_of PDL PDS DUL DUS g1 GzReadM.GZ_RD_FUEL
                                          (GzRdSFuel.GZ_RD_SFUEL g) (size * nitems) LEN RH1 W1)].
                   intros a k k' Pk [[HA [Pa Sa]] Wa].
                   split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa].
                ** intros r kept' [[_ [Pr _]] _]. apply GzRunFacts.gz_runL_ret; [lia | lia | exact Pr].
  Qed.

  

  Hypothesis LKW : GzReadRun.gz_look_runW_stmt.

  Theorem gzungetc_runK_of : GzRdRunW.gzungetc_runK_stmt.
  Proof using PDL LKW BR.
    intros g c [OK RD]. exists 12. unfold GzRdDinvS.GZUNGETC_RUN_TICKS, GzRdOpsM.gzungetc_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct OK as (_ & [[_ RH] | [WM _]] & _ & MO); [| rewrite EM in WM; discriminate WM].
      destruct (RD EM) as (WQ & UI & WB).
      pose proof (BR g WQ UI WB) as W.
      assert (HI : GzReadSkipWS.INVW g) by exact (conj (conj RH MO) W).
      eapply GzReadRunPf.gz_runL_bindN with (n1 := 4) (j1 := 4) (n2 := 8) (j2 := 8)
        (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1); [lia | lia | lia | |].
      + destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
        * apply andb_true_iff in EL as [_ H0]. apply Z.eqb_eq in H0.
          eapply GzReadRunPf.gz_runL_bindN with (n1 := 4) (j1 := 4) (n2 := 0) (j2 := 0) (R1 := GzReadRun.rrelW g);
            [lia | lia | lia | exact (LKW g (conj (conj RH H0) MO) W) |].
          intros r kept [[[RH1 MO1] [P1 _]] W1]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [exact P1 | exact (conj (conj RH1 MO1) W1)].
        * apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]].
      + intros g1 kept [P1 HI1]. cbv beta.
        destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)).
        * apply GzRunFacts.gz_runL_ret; [lia | lia | exact P1].
        * eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
            (R1 := fun g2 kept => Permutation (gz_blks g2) kept /\ GzReadSkipWS.INVW g2); [lia | lia | lia | |].
          -- unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g1 =? 0)).
             ++ eapply GzRunFacts.gz_runL_weaken;
                  [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipWS.INVW_msgok g1 HI1) | exact P1]];
                  [lia | lia |].
                intros g2 kept' [P ->].
                split; [exact P | apply GzReadReadWS.rdl_INVW_error; [exact HI1 | cbn; left; reflexivity]].
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia | split; [exact P1 | exact HI1]].
          -- intros g2 kept2 [P2 [[RH2 MO2] W2]]. cbv beta.
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 6) (j1 := 6) (n2 := 1) (j2 := 1) (R1 := GzReadRun.rrelW g2);
               [lia | lia | lia | |].
             ++ destruct (negb (gz_skip g2 =? 0)).
                ** eapply GzRunFacts.gz_runL_perm;
                     [exact P2 | | exact (GzReadRunW2PfS.gz_skip_runW2_of_PdL PDL g2 GzReadM.GZ_RD_FUEL
                                           (GzRdSFuel.GZ_RD_SFUEL g) (conj RH2 MO2) W2)].
                   intros a k k' Pk [[HA [Pa Sa]] Wa].
                   split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa].
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |].
                   split; [split; [exact (conj RH2 MO2) | split; [exact P2 | reflexivity]] | exact W2].
             ++ intros r kept3 [[[RH3 MO3] [P3 _]] W3]. cbv beta zeta.
                assert (HI3 : GzReadSkipWS.INVW (snd r)) by exact (conj (conj RH3 MO3) W3).
                destruct (fst r =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact P3]|].
                destruct (c <? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact P3]|].
                destruct (gz_have (snd r) =? 0).
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [snd]. rewrite rdw_blks_push_empty. exact P3.
                ** destruct (gz_have (snd r) =? 2 * gz_size (snd r)).
                   --- destruct (GzReadM.gz_serious (snd r)); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact P3]|].
                       eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                       +++ apply GzErrorRun.gz_error_runL; [exact MO3 | exact P3 |].
                           intros s Es b. injection Es as <-.
                           apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path _ HI3)|].
                           apply Nat.leb_le. reflexivity.
                       +++ intros g4 kept4 [P4 _]. apply GzRunFacts.gz_runL_ret; [lia | lia | exact P4].
                   --- apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [snd]. rewrite rdw_blks_push.
                       destruct (gz_next (snd r) =? 0); [rewrite rdw_blks_slide|]; exact P3.
  Qed.
End GetcK.
