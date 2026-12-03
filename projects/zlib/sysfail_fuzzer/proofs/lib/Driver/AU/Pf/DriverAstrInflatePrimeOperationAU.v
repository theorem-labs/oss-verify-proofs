(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePrimeCallAU DriverAstrInflatePrimeEntryAU DriverAstrInflatePrimeInputAU DriverAstrInflatePrimeNoteAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU InflatePrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePrimeBodyA DriverAstrInflatePrimeEntryAU InflatePrimeApplyA
  DriverAstrInflatePrimeCallAU DriverAstrInflatePrimeNoteAU DriverAstrInflatePrimeInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA A_hsiteSA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q:=InflatePrimeBodyA.
Section Run.
Context {rc:runConstT}.
Variable RESV:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec RESV.
#[local] Abbreviation ctx19 := (Q.ctx19 RESV).
#[local] Abbreviation st19c := (Q.st19c LR HP AI).
#[local] Abbreviation room19 := Q.room19.
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.
#[local] Abbreviation post19 := (Q.post19 LR HP AI).
#[local] Abbreviation presFA_trans19 := (Q.presFA_trans19 AI).
#[local] Abbreviation IP19 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeApplyA.PRIME19_cl RESV LR HP AI DriverAstrInflatePrimeCallAU.prime).
  Theorem operation_19 : DriverAstrOperationsAU.operation RESV 19%N.
  Proof.
    unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    lazymatch goal with
    | |- _ _ ?stage _ _ _ => change stage with
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV)
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD psa_so set_so_psa d)
    end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime.
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.entry.
    assert (CTX : ctx19 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    destruct MI as (c0 & MC0).
    assert (S0 : st19c F FB RNG d s m c0 sv).
    { split; [exact FPA|]. split; [exact MC0|]. split; [exists lo, mid; exact DF| exact DK]. }
    assert (RM0 : room19 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }

    apply Q.implMDA_prefix19. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.want FR fc _ RNG m).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply Q.implMDA_bindD19.
    { eapply (DriverAstrInflatePrimeEntryAU.want RESV close F FB RNG d s m c0 sv); [exact CTX| exact S0| exact RM0| exact XK| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold Q.wi_post19 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }

    assert (LP2 : 0 < zlength (d_prog d2)).
    { destruct RM2 as ((rr & lp) & gz & mf & di). rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ mf). exact lp. }
    pose proof S2 as (fp2 & inv2 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB RNG2 d2 s2 m2 c2 AOK ESP BK fp2 inv2 LP2) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rel2 & wf2).
    set (P:=to_bytes (d_prog d2)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A05_proof_2.cursor8_model05 HP _ _ d2 c2 rel2 wf2) as (read_model & pc2).
    change (u8DA d2=(u8_val c2 P,sd_pc d2 (u8_pc c2))) in read_model.
    pose proof (u8_val_range c2 P) as U8R.
    assert (EVB:-1+Z.of_N (fst (choiceDA 19 d2))=u8_val c2 P mod 19-1).
    { change (-1+Z.of_N (fst (let '(b,dx):=u8DA d2 in ((Z.to_N b mod 19)%N,dx)))=u8_val c2 P mod 19-1).
      rewrite read_model;cbn [fst]. rewrite N2Z.inj_mod,Z2N.id by lia. cbn;lia. }
    set (bits:=u8_val c2 P mod 19-1).
    assert (BTR:-2^31<=bits<2^31) by (unfold bits;pose proof (Z.mod_pos_bound (u8_val c2 P) 19 ltac:(lia));lia).
    eapply (B.implMDA_pure13 RNG2 (DslPrimD.dsl_choice 19) (choiceDA 19%N));
      [intros s0;apply Q.dsl_choice_run19|]. cbv beta.
    apply Q.implMDA_prefix19. unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.byte_read FR2 fc2 _ RNG2 m2).
    eapply ExecF.evtF_cut.
    { eapply (DriverAstrInflatePrimeInputAU.read RESV false F FB RNG2 d d2 s2 m2 c2 sv);[exact CTX|exact S2|exact RM2|exact FRM2]. }
    intros ms3 (m3 & rt3 & S3 & PR3 & RM3 & SK3 & _).
    destruct rt3 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fr3 & ->).
    unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.short_read fr3 fc2 _ RNG2 m3);apply ExecF.evtF_done.
    assert (d3:snd (choiceDA 19 d2)=sd_pc d2 (u8_pc c2)).
    { change (snd (let '(b,dx):=u8DA d2 in ((Z.to_N b mod 19)%N,dx))=sd_pc d2 (u8_pc c2)).
      rewrite read_model;reflexivity. }
    rewrite d3.
    pose proof (presFA_trans19 _ _ _ _ _ PR2 PR3) as PR03.
    eapply Q.implMDA_bindD19.
    { eapply (DriverAstrInflatePrimeInputAU.short RESV F FB RNG2 d (sd_pc d2 (u8_pc c2)) s2 m3 (VmCells.set_pc c2 (u8_pc c2)) sv);
        [exact CTX|exact S3|exact RM3|exact FRM2]. }
    cbv beta. intros value d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold Q.u16_post19 in PO4.
    destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & VR & S4 & PR4 & RM4 & SK4).
    destruct RT4 as (ra4 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR4 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
    pose proof (presFA_trans19 _ _ _ _ _ PR03 PR4) as PR04.

    apply Q.implMDA_prefix19. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.branch FR4 fc4 _ RNG4 pv (u8_val c2 P) value m4); [exact PVR|exact U8R| |].
    -
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (Q.implMDA_run19 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post19 F FB RNG RNG4 d d4 s4 m m4 sv _ _ DSL_SKIP 21);
        [exact FK04| exists c4; exact S4| exact FRM4| unfold DSL_SKIP; lia| exact PR04| exact RM4| lia].
    -
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      pose proof (SK4 slot hnv z ist pv (SK3 slot hnv z ist pv WRES)) as SRC.
      rewrite ?EVB. fold bits.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR.
      cbv beta iota.
      eapply Q.implMDA_bindD19.
      { eapply (IP19 F FB RNG4 d d4 s4 m4 c4 sv slot hnv z ist pv bits value ist' rcv);
          [exact CTX| exact S4| exact RM4| exact SRC| exact BTR| exact VR| exact EPR| exact FRM4]. }
      cbv beta. intros [] d5 s5' RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold Q.ip_post19 in PO5.
      destruct PO5 as (FK5 & fc5 & m5 & RT5 & FRM5 & RCR & S5 & PR5 & RM5).
      destruct RT5 as (ra5 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR5 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK5) as FK05.
      pose proof (presFA_trans19 _ _ _ _ _ PR04 PR5) as PR05.

      apply Q.implMDA_prefix19. unfold arm_regsSAU.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.note FR5 fc5 _ RNG5 m5).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply Q.implMDA_bindD19.
      { eapply (DriverAstrInflatePrimeNoteAU.note RESV F FB RNG5 d d5 s5' m5 sv bits value rcv); [exact CTX| exact S5| exact RM5| exact BTR| exact VR| exact RCR| exact FRM5]. }
      cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold Q.nt_post19 in PO6.
      destruct PO6 as (FK6 & y0 & fc6 & m6 & RT6 & FRM6 & S6 & PR6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 FK6) as FK06.
      pose proof (presFA_trans19 _ _ _ _ _ PR05 PR6) as PR06.

      apply (Q.implMDA_run19 RNG6 _ (fun d0 : DS => (ZArmsD.rc_okZ rcv, d0))); [intros s0; reflexivity|].
      unfold arm_regsSAU.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeWalkAU.exit_status FR6 fc6 _ RNG6 rcv m6); [exact RCR|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      rewrite (Q.snez_rc_okZ19 rcv).
      eapply (post19 F FB RNG RNG6 d d6 s6' m m6 sv _ _ (ZArmsD.rc_okZ rcv) 22);
        [exact FK06| exact S6| exact FRM6| exact (Q.rc_okZ_range19 rcv)| exact PR06| exact RM6| lia].
  Qed.

End Run.
