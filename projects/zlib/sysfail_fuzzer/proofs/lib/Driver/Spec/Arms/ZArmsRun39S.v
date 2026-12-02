(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
  GzRunS GzRunBig GzReadRun GzReadRunPf GzReadCP0 GzReadSzPf GzRdSFuel GzReadBig2Pf GzCloseRunNoWf DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsModelSD ZArmsWalkS ZArmsFactsS39_43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS GzReadReadWS GzRdRunOIS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCF F := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m F G).
#[local] Abbreviation SZ0 := GzReadSzPf.SZ0.
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).



Lemma gzread_runOI6 : forall F SF g len, GzRdRunOIS.OIG6 g -> 0 <= len ->
  exists j, GzRunFacts.gz_runL 9 j ZHooksD.G0
    (fun hk => GzReadM.gzread_m strerr gzerr LK (DCF F) hk F SF F len g) (gz_blks g) GzRdRunOIS.ROI6.
Proof.
  intros F SF g len OI LR. exists 9. unfold GzReadM.gzread_m.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
  - apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
  - apply negb_false_iff, Z.eqb_eq in EM.
    destruct (GzRdRunOIS.oi6_read g OI EM) as [HI SZ].
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
    + apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
    + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 9) (j2 := 9)
        (R1 := fun g0 kept => Permutation (gz_blks g0) kept /\ GzReadSkipWS.INVW g0 /\ SZ0 g0);
        [lia | lia | lia | |].
      * destruct (negb (gz_again g =? 0)).
        -- eapply GzRunFacts.gz_runL_weaken;
             [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipWS.INVW_msgok g HI) | apply Permutation_refl]];
             [lia | lia |].
           intros g0 kept [P ->].
           split; [exact P|].
           split; [apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity] | apply GzRdRunOIS.SZ0_error; exact SZ].
        -- apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | split; [exact HI | exact SZ]]].
      * intros g0 kept [P0 [HI0 SZa]]. cbv beta.
        destruct (2147483648 <=? len) eqn:EL2.
        -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0)
             (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1);
             [lia | lia | lia | |].
           ++ destruct (negb (GzReadM.gz_serious g0)).
              ** eapply GzRunFacts.gz_runL_weaken; [| | | apply GzErrorRun.gz_error_runL]; [lia | lia | | | |].
                 --- intros g1 kept' [P1 [alloc ->]].
                     split; [exact P1|].
                     split; [apply GzReadReadWS.rdl_INVW_error; [exact HI0 | cbn; repeat first [left; reflexivity | right]]|].
                     apply GzRdRunOIS.SZ0_error; exact SZa.
                 --- exact (GzReadSkipWS.INVW_msgok g0 HI0).
                 --- exact P0.
                 --- intros s Es b. injection Es as <-.
                     apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g0 HI0)|].
                     apply Nat.leb_le. reflexivity.
              ** apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact P0|]. split; [exact HI0 | exact SZa].
           ++ intros g1 kept' [P1 [HI1 SZ1]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
              intros ND. exact (conj P1 (GzRdRunOIS.oi6_of_INVW _ _ HI1 SZ1 P1 ND)).
        -- apply Z.leb_gt in EL2.
           eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 1) (j2 := 1)
             (R1 := fun r kept' => Permutation (gz_blks (snd r)) kept' /\ GzReadSkipWS.INVW (snd r) /\ SZ0 (snd r));
             [lia | lia | lia | exact (GzRdRunOIS.read_tail6 F SF g0 kept len P0 HI0 SZa ltac:(lia)) |].
           intros [bytes g1] kept1 [P1 [HI1 SZ1]]. cbn [fst snd] in *. cbv beta iota.
           destruct (length bytes =? 0)%nat.
           ++ destruct (GzReadM.gz_serious g1).
              ** apply GzRunFacts.gz_runL_ret; [lia | lia |].
                 intros ND. exact (conj P1 (GzRdRunOIS.oi6_of_INVW _ _ HI1 SZ1 P1 ND)).
              ** destruct (negb (gz_again g1 =? 0)).
                 --- eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
                       (R1 := fun _ kept => kept = kept1);
                       [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
                     intros e kept2 E. cbv beta in E. subst kept2.
                     eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                     +++ apply GzErrorRun.gz_error_runL; [exact (GzReadSkipWS.INVW_msgok g1 HI1) | exact P1 |].
                         intros s Es b. injection Es as <-.
                         apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g1 HI1)|].
                         apply GzReadRunPf.strerror_short.
                     +++ intros g2 kept3 [P2 [alloc ->]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                         pose proof (GzReadReadWS.rdl_INVW_error g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc HI1
                                       ltac:(cbn; repeat first [left; reflexivity | right])) as HI2.
                         intros ND.
                         exact (conj P2 (GzRdRunOIS.oi6_of_INVW _ _ HI2 (GzRdRunOIS.SZ0_error _ _ _ _ SZ1) P2 ND)).
                 --- apply GzRunFacts.gz_runL_ret; [lia | lia |].
                     intros ND. exact (conj P1 (GzRdRunOIS.oi6_of_INVW _ _ HI1 SZ1 P1 ND)).
           ++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
              intros ND. exact (conj P1 (GzRdRunOIS.oi6_of_INVW _ _ HI1 SZ1 P1 ND)).
Qed.

 
Theorem gzread_runOI : forall F SF g len, OIG g -> 0 <= len ->
  exists j, GzRunFacts.gz_runL 9 j ZHooksD.G0
    (fun hk => GzReadM.gzread_m strerr gzerr LK (DCF F) hk F SF F len g) (gz_blks g)
    (fun r kept => List.NoDup kept -> Permutation (gz_blks (snd r)) kept /\ OIG (snd r)).
Proof.
  intros F SF g len OB LR. destruct (GzRdRunOIS.oi6_of_OI g OB) as [O6 C6].
  destruct (gz_mode g =? GZ_READ) eqn:EM.
  - apply Z.eqb_eq in EM. destruct (gzread_runOI6 F SF g len O6 LR) as [j HJ]. exists j.
    eapply GzRunFacts.gz_runL_weaken;
      [| | | eapply (GzRdRunOIS.runL_keep _ _ _ _ _ _ (fun a => GzReadCP0.gz_cp0 (snd a))); [exact HJ|]]; [lia | lia | |].
    + intros r k [H6 C] ND. destruct (H6 ND) as [P O6r]. exact (conj P (GzRdRunOIS.oi_of_OIG6 _ O6r (fun _ => C))).
    + intros gh a gh' E.
      exact (GzReadCP0.gzread_m_cp0 strerr LK (DCF F) (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr F)
               (ZHooksS.hooksS ZHooksD.G0) F SF F len g gh a gh' (C6 EM) E).
  - exists 0. unfold GzReadM.gzread_m. rewrite EM. cbn [negb].
    apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OB]].
Qed.

 
Corollary gzread_runOI_arm : forall g len, OIG g -> 0 <= len ->
  exists j, GzRunFacts.gz_runL 9 j ZHooksD.G0
    (fun hk => GzReadM.gzread_m strerr gzerr LK (DCF GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                 GzReadM.GZ_RD_FUEL len g)
    (gz_blks g) (fun r kept => List.NoDup kept -> Permutation (gz_blks (snd r)) kept /\ OIG (snd r)).
Proof. intros g len. exact (gzread_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g len). Qed.

 
Theorem run39 : ZArmsFactsS39_43.RUN39_stmt.
Proof.
  intros g len HOI HL. split.
  - destruct (gzread_runOI_arm g len HOI (proj1 HL)) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzReadBig2Pf.gzread_big2 g len GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI HL).
Qed.

 
Theorem armPSD_39 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 39%N.
Proof. intros GZ sc. exact (ZArmsFactsS39_43.armPS_39_W _ (ZArmsWalkS.AM0D GZ) run39 sc). Qed.
Theorem armLSD_39 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 39%N.
Proof. intros GZ sc. exact (ZArmsFactsS39_43.armLS_39_W _ (ZArmsWalkS.AM0D GZ) run39 sc). Qed.
