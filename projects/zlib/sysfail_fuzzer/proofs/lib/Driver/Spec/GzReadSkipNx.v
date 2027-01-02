(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadFuel GzReadRun GzReadCP0
  GzReadRunPd GzReadRunPf GzReadTurnPf GzRdSFuel GzReadFuelSPf GzEAKeepLoad.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadFuelSPf.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

 
Section Stay.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Lemma avail_stay_eof : forall g gh rc g2 gh2, FP.sysok (ZHooksS.gs_sys gh) -> 0 <= gz_avail_in g <= gz_size g ->
    gz_avail_m StrError.strerror_m err hk g gh = MRet ((rc, g2), gh2) -> rc <> -1 ->
    (g2 = g /\ gh2 = gh /\ (gz_eof g <> 0 \/ gz_in g = None)) \/ gz_again g2 = 0 \/ FP.qm g2 gh2 < FP.qm g gh.
  Proof.
    intros g gh rc g2 gh2 OK AV H RC. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
    { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
    destruct (negb (gz_eof g =? 0)) eqn:EF.
    { apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left. split; [reflexivity|]. split; [reflexivity|].
      left. apply negb_true_iff, Z.eqb_neq in EF. exact EF. }
    destruct (gz_in g) as [[bi ii]|] eqn:EI.
    2: { apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left. split; [reflexivity|].
         split; [reflexivity|]. right. reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([[rcl bytes] g1] & gh1 & E1 & H).
    assert (LL : 0 <= gz_size g - gz_avail_in g) by lia.
    destruct (FP.gz_load_fl garb StrError.strerror_m _ _ gh ((rcl, bytes), g1) gh1 OK LL E1) as (_ & _ & F1 & _ & FD1).
    cbn [fst snd] in F1, FD1.
    destruct (rcl =? -1) eqn:RL.
    { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
    apply Z.eqb_neq in RL.
    apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ EG. subst g2.
    destruct (gz_again g1 =? 0) eqn:AG.
    { right; left. cbn. apply Z.eqb_eq in AG. exact AG. }
    right; right. apply Z.eqb_neq in AG.
    pose proof (FP.gz_load_again garb _ _ _ _ _ E1 RL AG) as NB. cbn [fst snd] in NB.
    assert (LB : 0 < Z.of_nat (length bytes)) by (destruct bytes; [contradiction | cbn; lia]).
    unfold FP.qm. cbn. rewrite FD1. cbn. cbn in F1. lia.
  Qed.

  

  Lemma look_fix : forall g gh rc g1 gh1, GzReadM.gz_rhinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    gz_look_m StrError.strerror_m err hk g gh = MRet ((rc, g1), gh1) -> rc <> -1 -> gz_how g1 = LOOK -> gz_how g = LOOK ->
    (gz_avail_in g1 = 0 /\ gz_eof g1 <> 0) \/ FP.qm g1 gh1 < FP.qm g gh
    \/ (g1 = g /\ gh1 = gh /\ gz_eof g <> 0 /\ gz_again g <> 0 /\ gz_avail_in g <> 0).
  Proof.
    intros g gh rc g1 gh1 RH W H RC HL1 HL. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok ga] & gha & Ea & H).
    destruct (FP.gz_look_alloc_exit garb g gh ok ga gha RH Ea) as (Sa & FDa & _ & HWa & AVa & ARa & OKa).
    assert (Wa : SysState.sys_wf (ZHooksS.gs_sys gha)) by (rewrite Sa; exact W).
    assert (Qa : FP.qm ga gha <= FP.qm g gh)
      by (pose proof RH as (_ & _ & _ & _ & _ & R6 & _); unfold FP.qm; rewrite Sa, FDa; destruct AVa as [->| ->]; lia).
    assert (IDa : 0 < gz_avail_in ga -> ga = g /\ gha = gh).
    { intros P. unfold gz_look_alloc in Ea.
      destruct (negb (gz_size g =? 0)) eqn:SZ.
      - apply GzReadCP0.sret_mret in Ea as (E & ->). injection E as _ ->. split; reflexivity.
      - destruct AVa as [AVa|AVa]; [|lia].
        pose proof RH as (_ & _ & R3 & _ & _ & R6 & _). apply negb_false_iff, Z.eqb_eq in SZ.
        destruct R3 as [(_ & _ & _) | (Hp & _)]; [|lia]. rewrite AVa in P. lia. }
    destruct (negb ok) eqn:NOK.
    { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
    apply negb_false_iff in NOK. destruct (OKa NOK) as (SP & IN & z & st & HS & C4).
    cbv zeta in H.
    assert (NOC : forall g2 gh2 (j : Z), ZIface.sbind (gz_inf_reset hk g2)
               (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP g3)))) gh2 = MRet ((rc, g1), gh1) ->
               False).
    { intros g2 gh2 j E. apply GzReadCP0.sbind_mret in E as (g3 & gh3 & _ & E). apply GzReadCP0.sret_mret in E as (E & _).
      injection E as _ EG. rewrite EG in HL1. cbn in HL1. unfold GZIP, LOOK in HL1. discriminate. }
    destruct ((gz_direct ga =? -1) || (gz_junk ga =? 0)).
    - destruct ((gz_junk ga =? 0) && (gz_avail_in ga =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc2 g2] & gh2 & E2 & H).
        destruct (rc2 =? -1) eqn:R2; [apply GzReadCP0.sret_mret in H as (E & _); injection E as E0 _; lia|].
        destruct (gz_avail_in g2 =? 0) eqn:A2; [|exfalso; exact (NOC _ _ _ H)].
        apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left.
        apply Z.eqb_eq in A2. apply Z.eqb_neq in R2. split; [exact A2|].
        exact (FP.gz_avail_eof garb StrError.strerror_m ga gha rc2 g2 gh2 (FP.sysok_of_wf _ Wa) ARa IN E2 R2 A2).
      + exfalso. exact (NOC _ _ _ H).
    - apply GzReadCP0.sbind_mret in H as ([rc2 g2] & gh2 & E2 & H).
      destruct (rc2 =? -1) eqn:R2; [apply GzReadCP0.sret_mret in H as (E & _); injection E as E0 _; lia|].
      apply Z.eqb_neq in R2.
      destruct (FP.gz_avail_fl garb StrError.strerror_m ga gha (rc2, g2) gh2 (FP.sysok_of_wf _ Wa) ARa E2) as (_ & _ & _ & Q2).
      cbn [snd] in Q2.
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:C0.
      + apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->.
        apply orb_true_iff in C0 as [C0|C0].
        * left. apply Z.eqb_eq in C0. split; [exact C0|].
          exact (FP.gz_avail_eof garb StrError.strerror_m ga gha rc2 g2 gh2 (FP.sysok_of_wf _ Wa) ARa IN E2 R2 C0).
        * apply andb_prop in C0 as (C0 & C1). apply negb_true_iff, Z.eqb_neq in C0.
          destruct (avail_stay_eof ga gha rc2 g2 gh2 (FP.sysok_of_wf _ Wa) ARa E2 R2) as [(-> & -> & EI)|[AG|QL]].
          -- destruct (Z.eq_dec (gz_avail_in ga) 0) as [A0|A0].
             ++ left. split; [exact A0|].
                exact (FP.gz_avail_eof garb StrError.strerror_m ga gha rc2 ga gha (FP.sysok_of_wf _ Wa) ARa IN E2 R2 A0).
             ++ right; right.
                assert (EF : gz_eof ga <> 0) by (destruct EI as [EI|EI]; [exact EI | exfalso; exact (IN EI)]).
                destruct (IDa ltac:(pose proof (proj1 ARa); lia)) as (EG & EH). subst ga gha.
                split; [reflexivity|]. split; [reflexivity|]. split; [exact EF|]. split; [exact C0 | exact A0].
          -- exfalso. exact (C0 AG).
          -- right; left. lia.
      + destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)); [exfalso; exact (NOC _ _ _ H)|].
        apply GzReadCP0.sret_mret in H as (E & _). injection E as _ EG. rewrite EG in HL1.
        destruct (gz_out g2) as [[bo oo]|]; cbn in HL1; unfold COPY, LOOK in HL1; discriminate.
  Qed.
End Stay.

 
Section Fix.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

  Lemma fetch_loop_fix : forall n g gh rc, FP.fj g gh -> gz_have g = 0 -> FP.fm g gh < Z.of_nat n ->
    ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> rc <> -1 ->
    gz_fetch_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr FP.CD) hk0 n g gh
      = MRet ((rc, g), gh) ->
    gz_how g = LOOK /\ gz_eof g <> 0 /\ gz_again g <> 0 /\ gz_avail_in g <> 0.
  Proof.
    intros n g gh rc J H0 M NE RC H.
    destruct n as [|n].
    { exfalso. destruct J as ((RH & _) & _). pose proof (FP.qm_nonneg g gh RH). pose proof (FP.fw_range g).
      unfold FP.fm in M. lia. }
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    cbn [gz_fetch_loop] in H. cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK) eqn:HL.
    -  
      apply Z.eqb_eq in HL.
      apply GzReadCP0.sbind_mret in H as ([rc1 g1] & gh1 & E1 & H). cbv beta iota in H.
      destruct (rc1 =? -1) eqn:R1.
      { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
      destruct (gz_how g1 =? LOOK) eqn:HL1.
      { apply GzReadCP0.sret_mret in H as (E & EH). injection E as E0 EG. subst g1 gh1. apply Z.eqb_neq in R1.
        destruct (look_fix ZHooksD.G0 g gh rc1 g gh RH W E1 R1 HL HL) as [(A0 & EF)|[QL|(_ & _ & EF & AG & AV)]].
        - exfalso. apply NE. split; [exact EF | exact A0].
        - lia.
        - split; [exact HL|]. split; [exact EF|]. split; [exact AG | exact AV]. }
      apply Z.eqb_neq in HL1.
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AG.
      +  
        apply andb_prop in AG as (AG & _). apply Z.eqb_eq in AG.
        destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
          as ([rc' g1'] & gh1' & es & E1' & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
        pose proof (eq_trans (eq_sym E1) E1') as EQ. injection EQ as <- <- <-.
        assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
        pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc1, g1) gh1 NC E1) as CP1. cbn [snd] in CP1.
        destruct (FP.look_exit ZHooksD.G0 g gh (rc1, g1) gh1 RH W E1) as (LQ & LF & _ & LH). cbn [snd] in LQ, LF, LH.
        assert (J1 : FP.fj g1 gh1).
        { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
        assert (FW : FP.fw g = 1) by (unfold FP.fw; rewrite HL; reflexivity).
        assert (M1 : FP.fm g1 gh1 < FP.fm g gh).
        { unfold FP.fm in *. destruct LH as [LH|[(LH & FR)|(LH & HV)]]; [rewrite HL in LH; contradiction | | contradiction].
          assert (FW1 : FP.fw g1 = 0) by (unfold FP.fw; rewrite LH; cbn; rewrite FR; reflexivity).
          rewrite FW1, FW. lia. }
        destruct (FP.fl_exit n g1 gh1 (rc, g) gh J1 AG ltac:(lia) H) as (_ & _ & X2). cbn [fst snd] in X2.
        destruct (X2 RC H0) as [(A0 & EF)|[X|(EG & _)]].
        * exfalso. apply NE. split; [exact EF | exact A0].
        * lia.
        * exfalso. apply HL1. rewrite <- EG. exact HL.
      + apply GzReadCP0.sret_mret in H as (E & _). injection E as _ EG. subst g1. exfalso. apply HL1. exact HL.
    - destruct (gz_how g =? COPY) eqn:HC.
      +  
        apply Z.eqb_eq in HC. specialize (CP HC).
        destruct (gz_out g) as [[bo oo]|].
        2:{ apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
        apply GzReadCP0.sbind_mret in H as ([[rc0 bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (FP.size_bound g RH) as SB.
        assert (L0 : 0 <= 2 * gz_size g) by lia.
        pose proof (GzReadCP0.gz_load_frame strerr hk0 _ _ gh _ gh1 E1) as (_ & LA). cbn in LA.
        destruct (rc0 =? -1) eqn:R0.
        { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
        apply Z.eqb_neq in R0.
        apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 EG.
        rewrite EG in H0, NE. cbn in H0, NE.
        assert (BN : bytes = []) by (destruct bytes; [reflexivity | cbn in H0; lia]).
        exfalso. apply NE. split.
        * exact (FP.gz_load_eof ZHooksD.G0 strerr _ _ gh ((rc0, bytes), g1) gh1 (FP.sysok_of_wf _ W) L0 E1 R0 BN).
        * rewrite LA. cbn. exact CP.
      + destruct (gz_how g =? GZIP) eqn:HG.
        2:{ apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (E & _).
            injection E; intros; lia. }
         
        apply Z.eqb_eq in HG.
        assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
        set (N0 := S (Z.to_nat (FP.dm g gh (2 * gz_size g) []))).
        apply GzReadCP0.sbind_mret in H as ([[rcx bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
        unfold GzReadFuel.rd_decomp in E1. cbv beta in E1.
        rewrite (FP.dec_out_at FP.CD g gh (le_n FP.CD) D W QB) in E1. fold N0 in E1.
        destruct (GzReadRunPd.gz_decomp_out_runW g N0 (conj (conj RH H0) MO) RW HG gh W)
          as ([[rc0 bytes0] g10] & gh10 & es & E10 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
        unfold GzReadFuel.rd_decomp in E10. cbv beta in E10. rewrite E10 in E1.
        injection E1 as <- <- <- <-.
        pose proof (FP.size_bound g RH) as SB.
        assert (DM0 : FP.dm g gh (2 * gz_size g) [] < Z.of_nat N0)
          by (unfold N0; pose proof (FP.qm_nonneg g gh RH); unfold FP.dm; cbn [length Z.of_nat]; lia).
        destruct (FP.dout_exit ZHooksD.G0 N0 g gh ((rc0, bytes0), g10) gh10 D W ltac:(unfold GZ_RD_BUF_MAX in SB; lia)
                    DM0 E10) as (DQ & DF & DH & DX). cbn [fst snd] in DQ, DF, DH, DX.
        destruct (rc0 =? -1) eqn:R0.
        { apply GzReadCP0.sret_mret in H as (E & _). injection E; intros; lia. }
        apply Z.eqb_neq in R0.
        destruct ((gz_have g10 =? 0) && ((gz_eof g10 =? 0) || (0 <? gz_avail_in g10))) eqn:AG.
        *  
          apply andb_prop in AG as (AG & EV). apply Z.eqb_eq in AG.
          assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun X => GzReadCP0.copy_not_gzip (eq_sym X))).
          pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 N0 g GzToOut (2 * gz_size g) gh ((rc0, bytes0), g10) gh10 NC E10)
            as NC1.
          cbn [snd] in NC1.
          assert (BN : bytes0 = []) by (destruct bytes0; [reflexivity | cbn in DH; lia]).
          assert (EV' : gz_eof g10 = 0 \/ 0 < gz_avail_in g10)
            by (apply orb_true_iff in EV as [EV|EV]; [left; apply Z.eqb_eq in EV; exact EV
                                                     | right; apply Z.ltb_lt in EV; exact EV]).
          destruct (DX R0 BN EV') as (LK & FQ).
          assert (J1 : FP.fj g10 gh10).
          { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
            split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | clear - DQ QB; lia]. }
          assert (M1 : FP.fm g10 gh10 < FP.fm g gh).
          { assert (FW1 : FP.fw g10 = 1) by (unfold FP.fw; rewrite LK; reflexivity).
            assert (FWg : FP.fw g = if FP.fresh g then 0 else 2) by (unfold FP.fw; rewrite HL, HG; reflexivity).
            unfold FP.fm. rewrite FW1, FWg. destruct (FP.fresh g) eqn:FR; [specialize (FQ eq_refl)|]; clear - FQ DQ; lia. }
          destruct (FP.fl_exit n g10 gh10 (rc, g) gh J1 AG ltac:(lia) H) as (_ & _ & X2). cbn [fst snd] in X2.
          destruct (X2 RC H0) as [(A0 & EF)|[X|(EG & _)]].
          -- exfalso. apply NE. split; [exact EF | exact A0].
          -- lia.
          -- exfalso. rewrite <- EG in LK. rewrite HG in LK. unfold GZIP, LOOK in LK. discriminate.
        *  
          apply GzReadCP0.sret_mret in H as (E & _). injection E as _ EG. subst g10.
          exfalso. apply NE.
          rewrite H0, Z.eqb_refl in AG. cbn in AG. apply orb_false_iff in AG as (EF & AP).
          pose proof RHE1 as ((_ & _ & _ & _ & _ & AV1 & _) & _). cbn [snd] in AV1.
          apply Z.eqb_neq in EF. apply Z.ltb_ge in AP. split; [exact EF | lia].
  Qed.

  

  Lemma fetch_fix : forall f g gh rc, FP.fj g gh -> gz_have g = 0 -> (GZ_RD_FUEL <= f)%nat ->
    ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> rc <> -1 ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh = MRet ((rc, g), gh) ->
    gz_how g = LOOK /\ gz_eof g <> 0 /\ gz_again g <> 0 /\ gz_avail_in g <> 0.
  Proof.
    intros f g gh rc J H0 LF NE RC H.
    pose proof (eq_trans (eq_sym (FP.fetch_at f g gh J H0 LF)) H) as H1. unfold gz_fetch_m in H1.
    destruct (gz_serious g && (gz_again g =? 0)).
    { apply GzReadCP0.sret_mret in H1 as (E & _). injection E; intros; lia. }
    pose proof (FP.fm_lt_fuel g gh J) as M.
    pose proof (FP.fl_stable GZ_RD_FUEL GZ_RD_FUEL GZ_RD_FUEL g gh J H0 M (le_n _) FP.CD_le) as E2.
    exact (fetch_loop_fix GZ_RD_FUEL g gh rc J H0 M NE RC (eq_trans (eq_sym E2) H1)).
  Qed.

   
  Lemma skip_turn_have : forall g gh, FP.fj g gh -> GzEAKeepLoad.gz_ea g -> gz_have g <> 0 ->
    gz_skip (GzReadM.gz_skip_have_m g) <> 0 ->
    FP.fj (GzReadM.gz_skip_have_m g) gh /\ GzEAKeepLoad.gz_ea (GzReadM.gz_skip_have_m g)
    /\ FP.sphi (GzReadM.gz_skip_have_m g) gh < FP.sphi g gh.
  Proof.
    intros g gh J EA HV S0.
    pose proof J as ((RH & _) & _). pose proof RH as (_ & _ & _ & H4 & _).
    assert (HP : 0 < gz_have g) by lia.
    split; [exact (FP.skip_have_fj g gh J HP)|].
    split; [exact (GzEAKeepLoad.skip_have_ear (gz_mode g) g (fun _ => EA) eq_refl)|].
    assert (F1 : FP.fm (GzReadM.gz_skip_have_m g) gh = FP.fm g gh) by reflexivity.
    assert (E1 : FP.ez (GzReadM.gz_skip_have_m g) = FP.ez g) by reflexivity.
    assert (K1 : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
    assert (H1 : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
    pose proof (Z.min_spec (gz_have g) (gz_skip g)) as MS.
    rewrite K1 in S0.
    assert (HZ1 : FP.hz (GzReadM.gz_skip_have_m g) = 1).
    { unfold FP.hz. rewrite H1. destruct MS as [(_ & MS)|(_ & MS)]; rewrite MS in S0 |- *; [rewrite Z.sub_diag; reflexivity | lia]. }
    assert (HZ0 : FP.hz g = 0)
      by (unfold FP.hz; destruct (gz_have g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]).
    unfold FP.sphi. rewrite F1, E1, K1, HZ1, HZ0. lia.
  Qed.

   
  Lemma skip_turn_fetch : forall f g gh rc g1 gh1, FP.fj g gh -> GzEAKeepLoad.gz_ea g -> gz_have g = 0 ->
    ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> (GZ_RD_FUEL <= f)%nat ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh = MRet ((rc, g1), gh1) ->
    ~ (rc = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 ->
    FP.fj g1 gh1 /\ GzEAKeepLoad.gz_ea g1 /\ FP.sphi g1 gh1 < FP.sphi g gh.
  Proof.
    intros f g gh rc g1 gh1 J EA HV NE LF E RE S1.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    pose proof (eq_trans (eq_sym (FP.fetch_at f g gh J HV LF)) E) as E1.
    destruct (GzReadRunPd.gz_fetch_runW g GZ_RD_FUEL (conj (conj RH HV) MO) RW gh W)
      as ([rc' g1'] & gh1' & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
    pose proof (eq_trans (eq_sym E1) E0) as EQ. injection EQ as <- <- <-.
    destruct (FP.fetch_exit g gh (rc, g1) gh1 J HV E1) as (Q1 & FD1 & X1). cbn [fst snd] in Q1, FD1, X1.
    pose proof (FP.gz_fetch_m_skip ZHooksD.G0 GZ_RD_FUEL GZ_RD_FUEL g gh (rc, g1) gh1 E1) as K1. cbn [snd] in K1.
    pose proof (GzReadCP0.gz_fetch_m_cp0 strerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL)
                  (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr GZ_RD_FUEL)
                  hk0 GZ_RD_FUEL g gh (rc, g1) gh1 CP E1) as CP1. cbn [snd] in CP1.
    pose proof (GzEAKeepLoad.gz_fetch_m_ea strerr GZ_RD_FUEL hk0 GZ_RD_FUEL g gh (rc, g1) gh1 EA E1) as EA1. cbn [snd] in EA1.
    assert (J1 : FP.fj g1 gh1).
    { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
    split; [exact J1|]. split; [exact EA1|].
    assert (HZ : FP.hz g = 1) by (unfold FP.hz; rewrite HV; reflexivity).
    assert (EZ : FP.ez g = 1).
    { unfold FP.ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
      exfalso. apply andb_prop in X as (X1' & X2'). apply NE.
      split; [apply negb_true_iff, Z.eqb_neq in X2'; exact X2' | apply Z.eqb_eq in X1'; exact X1']. }
    assert (FW1 : FP.fm g1 gh1 <= FP.fm g gh + 2)
      by (unfold FP.fm; pose proof (FP.fw_range g); pose proof (FP.fw_range g1); lia).
    assert (HZ1 : 0 <= FP.hz g1 <= 1) by (unfold FP.hz; destruct (gz_have g1 =? 0); lia).
    assert (EZ1 : 0 <= FP.ez g1 <= 1)
      by (unfold FP.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
    destruct (gz_have g1 =? 0) eqn:H1.
    - apply Z.eqb_eq in H1.
      assert (RC : rc <> -1) by (intros ->; apply RE; split; [reflexivity | exact H1]).
      destruct (X1 RC H1) as [(A1 & EF1)|[FM1|(EG & EH)]].
      + assert (EZ0 : FP.ez g1 = 0)
          by (unfold FP.ez; rewrite A1; cbn; destruct (gz_eof g1 =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]).
        unfold FP.sphi. rewrite K1, EZ0, HZ, EZ. lia.
      + unfold FP.sphi. rewrite K1, HZ, EZ. lia.
      +  
        exfalso. subst g1 gh1.
        destruct (fetch_fix GZ_RD_FUEL g gh rc J HV (le_n _) NE RC E1) as (HL & EF & AG & AV).
        assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
        destruct (EA NC EF) as [A|A]; contradiction.
    - assert (HZ0 : FP.hz g1 = 0) by (unfold FP.hz; rewrite H1; reflexivity).
      unfold FP.sphi. rewrite K1, HZ0, HZ, EZ. lia.
  Qed.
End Fix.

 
Inductive skip_nx (f : nat) : nat -> gzst -> ZHooksS.zgS -> Prop :=
| skip_nx_turn : forall (n : nat) (g : gzst) (gh : ZHooksS.zgS),
    n <> O ->
    (gz_have g <> 0 -> gz_skip (GzReadM.gz_skip_have_m g) <> 0 -> skip_nx f (pred n) (GzReadM.gz_skip_have_m g) gh) ->
    (gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
       forall (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
         gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
           (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f g gh = MRet ((rc, g1), gh1) ->
         ~ (rc = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 -> skip_nx f (pred n) g1 gh1) ->
    skip_nx f n g gh.

 
Lemma skip_nx_of : forall n f g gh, FP.fj g gh -> GzEAKeepLoad.gz_ea g -> FP.sphi g gh < Z.of_nat n ->
  (GZ_RD_FUEL <= f)%nat -> skip_nx f n g gh.
Proof.
  induction n as [|n IH]; intros f g gh J EA M LF.
  { exfalso. pose proof (FP.sphi_nonneg g gh J). lia. }
  apply skip_nx_turn; [discriminate | |].
  - intros HV S0. cbn [pred].
    destruct (skip_turn_have g gh J EA HV S0) as (J1 & EA1 & M1).
    apply IH; [exact J1 | exact EA1 | lia | exact LF].
  - intros HV NE rc g1 gh1 E RE S1. cbn [pred].
    destruct (skip_turn_fetch f g gh rc g1 gh1 J EA HV NE LF E RE S1) as (J1 & EA1 & M1).
    apply IH; [exact J1 | exact EA1 | lia | exact LF].
Qed.

 
Theorem skip_nx_entry : forall (f n : nat) (g : gzst) (gh : ZHooksS.zgS),
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzReadCP0.gz_cp0 g ->
  GzEAKeepLoad.gz_ea g ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
  (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= n)%nat -> skip_nx f n g gh.
Proof.
  intros f n g gh RHE RW W CP EA F2 LF LN.
  pose proof (FP.fj_intro g gh RHE RW W CP F2) as J.
  apply (skip_nx_of n f g gh J EA); [| exact LF].
  pose proof (FP.sphi_lt_sfuel g gh J) as S.
  pose proof (proj1 (Nat2Z.inj_le (GzRdSFuel.GZ_RD_SFUEL g) n) LN) as LZ. lia.
Qed.

 
Lemma skip_nx_mono : forall f n g gh, skip_nx f n g gh -> forall m, (n <= m)%nat -> skip_nx f m g gh.
Proof.
  intros f n g gh H. induction H as [n g gh N C2 IH2 C3 IH3]. intros m L.
  apply skip_nx_turn; [lia | |].
  - intros HV S0. apply (IH2 HV S0). lia.
  - intros HV NE rc g1 gh1 E RE S1. apply (IH3 HV NE rc g1 gh1 E RE S1). lia.
Qed.

 
Lemma skip_nx_run : forall f n g gh, skip_nx f n g gh -> forall a r gh', (n <= a)%nat ->
  gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) n f g gh = MRet (r, gh') ->
  gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) a f g gh = MRet (r, gh').
Proof.
  intros f n g gh H. induction H as [n g gh N C2 IH2 C3 IH3]. intros a r gh' L R.
  destruct n as [|n]; [contradiction|]. destruct a as [|a]; [lia|].
  cbn [gz_skip_loop] in R |- *. cbv beta iota zeta in R |- *.
  destruct (negb (gz_have g =? 0)) eqn:HV.
  - apply negb_true_iff, Z.eqb_neq in HV.
    destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0) eqn:S0; [exact R|].
    apply Z.eqb_neq in S0. exact (IH2 HV S0 a r gh' ltac:(cbn [pred]; lia) R).
  - apply negb_false_iff, Z.eqb_eq in HV.
    destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE; [exact R|].
    assert (NE : ~ (gz_eof g <> 0 /\ gz_avail_in g = 0)).
    { intros (EF & A0). apply Z.eqb_neq in EF. rewrite EF, A0 in EE. cbn in EE. discriminate. }
    apply GzReadCP0.sbind_mret in R as ([rc g1] & gh1 & E & R). cbv beta iota in R.
    rewrite (FP.sbind_ret _ _ gh _ _ E). cbv beta iota.
    destruct ((rc =? -1) && (gz_have g1 =? 0)) eqn:RE; [exact R|].
    destruct (gz_skip g1 =? 0) eqn:S1; [exact R|].
    assert (RE' : ~ (rc = -1 /\ gz_have g1 = 0)).
    { intros (R1 & H1). rewrite R1, H1 in RE. cbn in RE. discriminate. }
    apply Z.eqb_neq in S1.
    exact (IH3 HV NE rc g1 gh1 E RE' S1 a r gh' ltac:(cbn [pred]; lia) R).
Qed.
