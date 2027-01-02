(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflatePrimeEntryAU DriverAstrOperationsAU DriverAstrPrimeHandleCallAU DriverAstrPrimeInputAU DriverAstrPrimeNoteAU DriverAstrPrimePendingAU DriverAstrPrimeScopeAU DriverAstrPrimeUpdateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DriverAstrPrimeScopeAU PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PrimeStepsAU PrimeWalkAU.
Module Q09:=DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflatePrimeEntryAU DriverAstrPrimeUpdateAU DriverAstrPrimePendingAU DriverAstrPrimeNoteAU DriverAstrPrimeHandleCallAU DriverAstrPrimeInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 DeflateApi2 Deflate.
Section Operation.
Context {rc:runConstT}.
Variable RESV:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec RESV.
#[local] Abbreviation ctx09 := (Q09.ctx09 RESV).
#[local] Abbreviation SCOPE09 := (DriverAstrPrimeScopeAU.open_scope RESV).
#[local] Abbreviation UNSCOPE09 := (DriverAstrPrimeScopeAU.close_scope RESV).
#[local] Abbreviation OPEN09 := (DriverAstrPrimeScopeAU.inside_scope RESV).
#[local] Abbreviation PEND09a := (DriverAstrPrimePendingAU.first RESV).
#[local] Abbreviation PEND09b := (DriverAstrPrimePendingAU.second RESV).
#[local] Abbreviation RESET09 := (DriverAstrPrimeUpdateAU.reset RESV).
#[local] Abbreviation PRIME09 := (DriverAstrPrimeUpdateAU.prime RESV).
#[local] Abbreviation NOTE09 := (DriverAstrPrimeNoteAU.note RESV).
#[local] Abbreviation HSET09 := (DriverAstrPrimeHandleCallAU.call RESV).
#[local] Abbreviation U16_09 := (DriverAstrPrimeInputAU.short RESV).
#[local] Abbreviation STORE09 := (DriverAstrDeflatePrimeEntryAU.store RESV).
#[local] Abbreviation WD09 := (DriverAstrDeflatePrimeEntryAU.want RESV close).
#[local] Abbreviation implMDA_seq09 := (B.implMDA_seq13).
#[local] Abbreviation implMDA_prefix09 := (B.implMDA_prefix13).
#[local] Abbreviation implMDA_run09 := (B.implMDA_run13).
#[local] Abbreviation implMDA_pure09 := (B.implMDA_pure13).
#[local] Abbreviation implMDA_bindD09 := (B.implMDA_bindD13).
#[local] Abbreviation minvc_meminv09 := (B.minvc_meminv13 LR HP AI).
#[local] Abbreviation minvc_glob09 := (B.minvc_glob13 LR HP AI).
#[local] Abbreviation hn_num09 := (B.hn_num13 RESV).
#[local] Abbreviation rng_hn09 := (B.rng_hn13 RESV).
#[local] Abbreviation presFA_trans09 := (B.presFA_trans13 AI).
#[local] Abbreviation post09 := (B.post13 LR HP AI).
#[local] Abbreviation rc_okZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ).
#[local] Abbreviation room09 := (Q09.room09).
#[local] Abbreviation ch09 := (Q09.ch09).
#[local] Abbreviation u8D09 := (Q09.u8D09).
#[local] Abbreviation hs09 := (Q09.hs09).
#[local] Abbreviation rc_okZ_range09 := (Q09.rc_okZ_range09).
#[local] Abbreviation land_m257_range09 := (Q09.land_m257_range09).
#[local] Abbreviation pend_check14A9 := (Q09.pend_check14A9).
#[local] Abbreviation reset14_pending0A9 := (Q09.reset14_pending0A9).
#[local] Abbreviation wd_post09 := (Q09.wd_post09 LR HP AI).
#[local] Abbreviation u16_post09 := (Q09.u16_post09 LR HP AI).
#[local] Abbreviation IN09 := (DriverAstrPrimeScopeAU.frame).
#[local] Abbreviation dprime14 := (Api14.deflatePrime14_m).
#[local] Abbreviation dreset14 := (Api14.deflateReset14_m).
#[local] Abbreviation dpend14 := (DeflateApi2.deflatePending14_m).
#[local] Abbreviation dcheck := (Deflate.deflateStateCheck).
#[local] Abbreviation fpk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk).
#[local] Abbreviation evtF_doneA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done).
  Lemma bail09 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (cx : vmc)
      (sv : list word) (hw p q : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    ctx09 F FB sv -> fpk (ac_L F) RNG RNGx -> IN09 F FB RNGx dx sx mx cx sv hw p q -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room09 d k dx -> 0 <= k <= 64 ->
    evtFA psegsAUS RNGx
      (fun ms' => fpk (ac_L F) RNG RNGx
                  /\ arm_postSAU LR HP AI F FB 9%N d m sv (wz (ac_gp F)) (wz RATP_A) (rc0, dx) sx RNGx ms')
      (MS (arm_regsSAU F FB (wz rc0) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
          FRx (wz SA9_BAIL) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros CTX FK INx FRMx RC PRx RMx K.
    destruct (UNSCOPE09 F FB RNGx dx sx mx cx sv hw p q CTX INx) as (e58 & e60 & USF0 & USF1 & UMI & UC58 & UC60 & UR58 & UR60 & UCL).
    unfold arm_regsSAU.
    eapply (sa9_bail FRx fcx (shadow_of FB) _ RNGx e58 e60 mx);
      [exact USF0| exact USF1| exact UMI| exact UC58| exact UC60| exact UR58| exact UR60|].
    intros mE MUE WME MIE CE58 CE60 yE. apply evtF_doneA.
    destruct (UCL mE MUE WME MIE CE58 CE60) as [SE PRE'].
    eapply (post09 F FB RNG RNGx d dx sx m mE sv hw _ _ rc0 k);
      [exact FK| exists cx; exact SE| exact FRMx| exact RC| exact (presFA_trans09 _ _ _ _ _ PRx PRE')| exact RMx| exact K].
  Qed.

  Ltac prime09 F FB RNG d m sv hw CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW INJ PRJ RMJ FRMJ z1 ds1 n1 mJ cJ pJ qJ FRJ fcJ
               PENDJ STATJ U8R :=
    let MEMIJ := fresh "MEMIJ" in let FPAJ := fresh "FPAJ" in let JF0 := fresh "JF0" in let JF1 := fresh "JF1" in
    let JL1 := fresh "JL1" in let JL2 := fresh "JL2" in let JRL1 := fresh "JRL1" in let JRL2 := fresh "JRL2" in
    let JHN := fresh "JHN" in let JZ := fresh "JZ" in
    destruct (OPEN09 F FB RNG4 (hs09 d4 slot z1 ds1 n1) s4 mJ cJ sv hw pJ qJ CTX INJ)
      as (MEMIJ & FPAJ & JF0 & JF1 & JL1 & JL2 & JRL1 & JRL2 & JHN & JZ);
    apply implMDA_prefix09; unfold arm_regsSAU;
    eapply (sa9_s6 FRJ fcJ FB _ RNG4 _ pJ qJ mJ); [exact U8R|exact JF0| exact JF1| exact MEMIJ| exact JL1| exact JL2| exact JRL1| exact JRL2|];
    let mK := fresh "mK" in let MUK := fresh "MUK" in let WMK := fresh "WMK" in let MIK := fresh "MIK" in
    let KL1 := fresh "KL1" in let KL2 := fresh "KL2" in let INK := fresh "INK" in let PRJK := fresh "PRJK" in
    intros mK MUK WMK MIK KL1 KL2; apply evtF_doneA;
    destruct (JZ mK MUK WMK MIK KL1 KL2) as [INK PRJK];
    let ds2 := fresh "ds2" in let rcp := fresh "rcp" in let EPR := fresh "EPR" in
    lazymatch goal with |- context [dprime14 ?a ?b ?c] => destruct (dprime14 a b c) as [ds2 rcp] eqn:EPR end;
    cbv beta iota zeta;
    eapply implMDA_seq09;
    [ eapply (PRIME09 F FB RNG4 d d4 s4 mK cJ sv hw (wz 0) (wz 0) slot n1 z1 ds1 ds2 pv _ u rcp);
        [exact CTX| exact INK| exact RMJ| exact NPW| assumption| exact FRMJ| exact BMR| exact UR| exact PENDJ| exact STATJ| exact EPR] |];
    let msL := fresh "msL" in let RCL := fresh "RCL" in let fcL := fresh "fcL" in let mL := fresh "mL" in
    let RTL := fresh "RTL" in let FRML := fresh "FRML" in let PRKL := fresh "PRKL" in let INL := fresh "INL" in
    let RML := fresh "RML" in let FRL := fresh "FRL" in
    intros msL (RCL & fcL & mL & RTL & FRML & PRKL & INL & RML);
    destruct RTL as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRL & ->);
    apply implMDA_prefix09; unfold arm_regsSAU;
    eapply (sa9_s7 FRL fcL _ RNG4 mL); apply evtF_doneA;
    let prc2 := fresh "prc2" in let pend2 := fresh "pend2" in let pbits2 := fresh "pbits2" in let EP2 := fresh "EP2" in
    lazymatch goal with |- context [dpend14 ?a] => destruct (dpend14 a) as [[prc2 pend2] pbits2] eqn:EP2 end;
    cbv beta iota zeta;
    eapply implMDA_seq09;
    [ eapply (PEND09b F FB RNG4 d d4 s4 mL cJ sv hw (wz 0) (wz 0) slot n1 z1 ds2 pv _ prc2 pend2 pbits2);
        [exact CTX| exact INL| exact RML| exact NPW| assumption| exact FRML| exact EP2] |];
    let msM := fresh "msM" in let PDM := fresh "PDM" in let PBM := fresh "PBM" in let yM := fresh "yM" in
    let fcM := fresh "fcM" in let mM := fresh "mM" in let RTM := fresh "RTM" in let FRMM := fresh "FRMM" in
    let PRLM := fresh "PRLM" in let INM := fresh "INM" in let RMM := fresh "RMM" in let FRM' := fresh "FRM'" in
    intros msM (PDM & PBM & yM & fcM & mM & RTM & FRMM & PRLM & INM & RMM);
    destruct RTM as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRM' & ->);
     
    eapply (implMDA_pure09 RNG4 _ (fun d0 : DS => (tt, hs09 d0 slot z1 ds2 n1))); [intros ?; reflexivity|];
    cbn [fst snd]; cbv beta;
    let MEMIM := fresh "MEMIM" in let FPAM := fresh "FPAM" in let MF0 := fresh "MF0" in let MF1 := fresh "MF1" in
    let ML1 := fresh "ML1" in let ML2 := fresh "ML2" in let MRL1 := fresh "MRL1" in let MRL2 := fresh "MRL2" in
    let MHN := fresh "MHN" in let MZ := fresh "MZ" in
    destruct (OPEN09 F FB RNG4 (hs09 d4 slot z1 ds2 n1) s4 mM cJ sv hw (wz pend2) (wz pbits2) CTX INM)
      as (MEMIM & FPAM & MF0 & MF1 & ML1 & ML2 & MRL1 & MRL2 & MHN & MZ);
    apply implMDA_prefix09; unfold arm_regsSAU;
    eapply (sa9_s8 FRM' fcM (V_A F) FB _ RNG4 pend2 pbits2 mM);
      [exact MF0| exact MF1| exact PDM| exact PBM| exact ML1| exact ML2| exact MRL1| exact MRL2|];
    apply evtF_doneA;
    eapply implMDA_bindD09;
    [ eapply (NOTE09 F FB RNG4 d (hs09 d4 slot z1 ds2 n1) s4 mM cJ sv hw (wz pend2) (wz pbits2) _ u rcp pend2 pbits2);
        [exact CTX| exact INM| exact RMM| exact BMR| exact UR| exact RCL| exact PDM| exact PBM| exact FRMM] |];
    let dN := fresh "dN" in let sN := fresh "sN" in let RNGN := fresh "RNGN" in let msN := fresh "msN" in
    let FKN := fresh "FKN" in let yN := fresh "yN" in let fcN := fresh "fcN" in let mN := fresh "mN" in
    let RTN := fresh "RTN" in let FRMN := fresh "FRMN" in let INN := fresh "INN" in let PRMN := fresh "PRMN" in
    let RMN := fresh "RMN" in let FRN := fresh "FRN" in let cN := fresh "cN" in
    cbv beta; intros [] dN sN RNGN msN (FKN & yN & fcN & mN & cN & RTN & FRMN & INN & PRMN & RMN);
    destruct RTN as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRN & ->);
     
    apply (implMDA_run09 RNGN _ (fun d0 : DS => (rc_okZ rcp, d0))); [intros ?; reflexivity|];
    unfold arm_regsSAU;
    eapply (sa9_s9 FRN fcN _ RNGN rcp mN); [exact RCL|];
    eapply (bail09 F FB RNG RNGN d dN sN m mN cN sv hw (wz pend2) (wz pbits2) (rc_okZ rcp) 22);
      [ exact CTX
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FKN)
      | exact INN | exact FRMN | exact (rc_okZ_range09 rcp)
      | exact (presFA_trans09 _ _ _ _ _ (presFA_trans09 _ _ _ _ _ (presFA_trans09 _ _ _ _ _
                 (presFA_trans09 _ _ _ _ _ PRJ PRJK) PRKL) PRLM) PRMN)
      | exact RMN | lia ].

  Theorem operation_9 : DriverAstrOperationsAU.operation RESV 9%N.
  Proof.
    unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    lazymatch goal with
    | |- _ _ ?stage _ _ _ => change stage with
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV)
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD psa_so set_so_psa d)
    end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime.
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeWalkAU.entry_address.
    assert (CTX : ctx09 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num09 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn09 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAUS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv09 _ _ _ _ _ _ MC0)).
    destruct (STORE09 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room09 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply implMDA_prefix09. unfold arm_regsSAU.
    eapply (sa9_s0 FR fc (ac_s1 F) FB _ RNG w0 m); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply evtF_doneA.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) (winArmSAU F FB) m m1 XK PR01
      (minvc_glob09 _ _ _ _ _ _ MC1)) as KIT1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ KIT1) as [[_ [_ LOC1]] _].
    eapply B.implMDA_bindD13.
    { eapply (WD09 F FB RNG d s m1 sv);
        [exact CTX|exact S1|exact RM0|exact (conj LOC1 KIT1)|exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post09 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans09 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| cbn in WRES; rewrite WRES; lia]. }
     
    assert (LP2 : 0 < zlength (d_prog d2)).
    { destruct RM2 as ((rr & lp) & gz & mf & di). rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ mf). exact lp. }
    pose proof S2 as (fp2 & inv2 & _).
    pose proof CTX as (_ & frame0 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB RNG2 d2 s2 m2 c2 AOK ESP BK fp2 inv2 LP2) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rel2 & wf2).
    set (P:=to_bytes (d_prog d2)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A05_proof_2.cursor8_model05 HP _ _ d2 c2 rel2 wf2) as (read_model & pc2).
    change (u8D09 d2=(u8_val c2 P,sd_pc d2 (u8_pc c2))) in read_model.
    pose proof (u8_val_range c2 P) as U8R.
    assert (EB:Z.of_N (fst (ch09 18 d2))=u8_val c2 P mod 18).
    { unfold ch09. cbn [fst]. change ((18 =? 0)%N) with false. cbv iota.
      rewrite read_model;cbn [fst]. rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity. }
    assert (BMR:0<=u8_val c2 P mod 18<18) by (apply Z.mod_pos_bound;lia).
    eapply (implMDA_pure09 RNG2 _ (ch09 18)); [intros s0; reflexivity|]. cbv beta.
    apply implMDA_prefix09. unfold arm_regsSAU. eapply (byte_entry FR2 fc2 _ RNG2 m2).
    eapply ExecF.evtF_cut.
    { eapply (DriverAstrPrimeInputAU.read RESV false F FB RNG2 d d2 s2 m2 c2 sv hw2 w pv);[exact CTX|exact S2|exact RM2|exact WRES|exact FRM2]. }
    intros ms3 (m3 & rt3 & S3 & PR23 & RM3 & WR3 & _).
    destruct rt3 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fr3 & ->).
    unfold arm_regsSAU. eapply (short_entry fr3 fc2 _ RNG2 m3); apply evtF_doneA.
    change (snd (ch09 18 d2)) with (snd (u8D09 d2)). rewrite read_model. cbn [snd].
    pose proof (presFA_trans09 _ _ _ _ _ PR02 PR23) as PR03.
    eapply implMDA_bindD09.
    { eapply (U16_09 F FB RNG2 d (sd_pc d2 (u8_pc c2)) s2 m3 (VmCells.set_pc c2 (u8_pc c2)) sv hw2 w pv);
        [exact CTX| exact S3| exact RM3|exact WR3| exact FRM2]. }
    cbv beta. intros u d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold u16_post09 in PO4.
    destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & S4 & PR4 & RM4 & WRES4 & UR).
    destruct RT4 as (ra4 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR4 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
    pose proof (presFA_trans09 _ _ _ _ _ PR03 PR4) as PR04.
    cbv beta zeta. rewrite ?EB.
     
    destruct (SCOPE09 F FB RNG4 d4 s4 m4 c4 sv hw2 CTX S4)
      as (b58 & b60 & w1 & w2 & F0 & F1 & SF0 & SF1 & AP & MEMI4 & C58 & L1 & C60 & L2 & R58 & RL1 & R60 & RL2 & SCL).
    apply implMDA_prefix09. unfold arm_regsSAU.
    eapply (sa9_s2 FR4 fc4 FB (shadow_of FB) _ RNG4 b58 b60 w1 w2 m4);
      [exact F0| exact F1| exact SF0| exact SF1| exact AP| exact MEMI4| exact C58| exact L1| exact C60| exact L2
      | exact R58| exact RL1| exact R60| exact RL2|].
    intros m5 MU5 WM5 MI5 C58' L1' C60' L2'.
    destruct (SCL m5 MU5 WM5 MI5 C58' L1' C60' L2') as [IN5 PR45].
    pose proof (presFA_trans09 _ _ _ _ _ PR04 PR45) as PR05.
    eapply (sa9_n FR4 fc4 _ RNG4 pv m5); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES4 as (X & _); exfalso; lia|].
      apply evtF_doneA. cbv beta iota zeta.
      apply (implMDA_run09 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      eapply (bail09 F FB RNG RNG4 d d4 s4 m m5 c4 sv hw2 (wz 0) (wz 0) DSL_SKIP 21);
        [exact CTX| exact FK04| exact IN5| exact FRM4| unfold DSL_SKIP; lia| exact PR05| exact RM4| lia].
    -  
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES4)].
      apply evtF_doneA. cbv beta iota zeta.
      destruct (dpend14 ds) as [[prc0 pend0] pbits0] eqn:EP0. cbv beta iota zeta.
      pose proof WRES4 as (PVP & HWE & SLT4 & HNR & NTH4 & NPW).
      eapply implMDA_seq09.
      { eapply (PEND09a F FB RNG4 d d4 s4 m5 c4 sv hw2 (wz 0) (wz 0) slot hnv z ds pv prc0 pend0 pbits0);
          [exact CTX| exact IN5| exact WRES4| exact RM4| exact FRM4| exact EP0]. }
      intros ms6 (PDR & PBR & y6 & fc6 & m6 & RT6 & FRM6 & PR56 & IN6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (presFA_trans09 _ _ _ _ _ PR05 PR56) as PR06.
      destruct (OPEN09 F FB RNG4 (hs09 d4 slot z ds hnv) s4 m6 c4 sv hw2 (wz pend0) (wz pbits0) CTX IN6)
        as (MEMI6 & FPA6 & OF0 & OF1 & OL1 & OL2 & ORL1 & ORL2 & OHN & OZ).
      rewrite HWE in OHN.
       
      apply implMDA_prefix09. unfold arm_regsSAU.
      eapply (sa9_s3 FR6 fc6 (ac_s1 F) FB _ RNG4 pv hnv pend0 m6);
        [exact S0| exact SB| exact OF0| exact OF1| exact HNR| lia
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.c8_cb8S psegsAUS m6 _ _ OHN)
        | exact OL1| exact (rng_hn09 F FB sv RNG4 CTX FPA6)| exact ORL1| |].
      +  
        intros NEED. apply evtF_doneA.
        lazymatch goal with |- context [orb (negb ?a) (negb ?b)] =>
          replace (orb (negb a) (negb b)) with true by (symmetry; exact NEED) end.
        cbv beta iota zeta.
        destruct (dreset14 ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER. cbv beta iota zeta.
        eapply implMDA_seq09.
        { eapply (RESET09 F FB RNG4 d d4 s4 m6 c4 sv hw2 (wz pend0) (wz pbits0) slot hnv z ds dsr zr pv);
            [exact CTX| exact IN6| exact RM6| exact NPW| exact SLT4| exact FRM6| exact ER]. }
        intros ms7 (RCR & STAT & fc7 & m7 & RT7 & FRM7 & PR67 & IN7 & RM7).
        destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
        pose proof (presFA_trans09 _ _ _ _ _ PR06 PR67) as PR07.
        destruct (OPEN09 F FB RNG4 (hs09 d4 slot (zr_strm zr) dsr hnv) s4 m7 c4 sv hw2 (wz pend0) (wz pbits0) CTX IN7)
          as (MEMI7 & FPA7 & PF0 & PF1 & PL1 & PL2 & PRL1 & PRL2 & PHN & PZ).
        rewrite HWE in PHN.
        apply implMDA_prefix09. unfold arm_regsSAU.
        eapply (after_reset FR7 fc7 (ac_s1 F) _ RNG4 (zr_rc zr) hnv pv m7);
          [exact S0| exact SB| exact S8| exact RCR| exact HNR| exact MEMI7| exact PHN| exact (rng_hn09 F FB sv RNG4 CTX FPA7)| |].
        *  
          intros RNZ. apply evtF_doneA.
          lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
            replace (x =? y) with false by (symmetry; apply Z.eqb_neq; exact RNZ) end.
          cbn [negb]. cbv beta iota.
          eapply (implMDA_pure09 RNG4 _ (fun d0 : DS => (tt, hs09 d0 slot (zr_strm zr) dsr hnv))); [intros s0; reflexivity|].
          cbn [fst snd]. cbv beta.
          apply (implMDA_run09 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
          eapply (bail09 F FB RNG RNG4 d _ s4 m m7 c4 sv hw2 (wz pend0) (wz pbits0) DSL_SKIP 21);
            [exact CTX| exact FK04| exact IN7| exact FRM7| unfold DSL_SKIP; lia| exact PR07| exact RM7| lia].
        *  
          intros RZ. eapply ExecF.evtF_cut.
          { eapply (HSET09 F FB RNG4 d d4 s4 m7 c4 sv hw2 (wz pend0) (wz pbits0) slot hnv (zr_strm zr) dsr pv);
              [exact CTX|exact IN7|exact RM7|exact NPW|exact PVP|exact SLT4|exact HNR|exact (STAT RZ)]. }
          intros ms8 (m8 & c8 & a08 & rt8 & IN8 & PR78 & RM8 & NPW8).
          destruct rt8 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fr8 & ->).
          apply evtF_doneA.
             pose proof (presFA_trans09 _ _ _ _ _ PR07 PR78) as PR08.
             lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
               replace (x =? y) with true by (symmetry; apply Z.eqb_eq; exact RZ) end.
             cbn [negb]. cbv beta iota.
              
             assert (PEND1 : dcheck dsr = false -> ds_pending dsr = 0).
             { intros _.
               exact (reset14_pending0A9 ds (mkZCall [] 0 z) dsr zr ER RZ). }
             assert (STAT1 : dcheck dsr = false -> ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
             { intros _. exact (STAT RZ). }
             prime09 F FB RNG d m sv hw2 CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW8 IN8 PR08 RM8 FRM7
                     (zr_strm zr) dsr (Z.land hnv (-257)) m8
                     c8 (wz pend0) (wz pbits0) fr8 fc7 PEND1 STAT1 U8R.
      +  
        intros NEED y10. apply evtF_doneA.
        lazymatch goal with |- context [orb (negb ?a) (negb ?b)] =>
          replace (orb (negb a) (negb b)) with false by (symmetry; exact NEED) end.
        cbv beta iota zeta.
        lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
          replace (x =? y) with true by reflexivity end.
        cbn [negb]. cbv beta iota.
         
        pose proof NEED as NF. cbv zeta in NF.
        apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
        apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
        assert (PEND0 : dcheck ds = false -> ds_pending ds = 0).
        { intros CHK.
          exact (pend_check14A9 ds prc0 pend0 pbits0 EP0 CHK PZ0). }
        assert (STAT0 : dcheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).
        { intros _. pose proof S4 as (_ & MC4 & _).
          destruct MC4 as (LA4 & LBL4 & errv4 & _ & _ & _ & _ & _ & _ & LR4 & _).
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotA.LR_DEF_UNUSED_lawA_ok _ _ _ _ _ _ _ m4 d4 (pws c4) LA4 LBL4 slot z ds hnv (proj1 LR4) SLT4 NTH4 UZ). }
        prime09 F FB RNG d m sv hw2 CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW IN6 PR06 RM6 FRM6
                z ds hnv m6 c4 (wz pend0) (wz pbits0) FR6 fc6 PEND0 STAT0 U8R.
  Qed.

End Operation.
