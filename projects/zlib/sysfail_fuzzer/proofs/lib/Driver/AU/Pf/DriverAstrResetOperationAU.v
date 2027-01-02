(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrResetEntryAU DriverAstrResetHandleAU DriverAstrResetResultAU DriverAstrResetRouteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateResetNoteA DeflateResetEntryA DeflateResetResultA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ResetRouteAU ResetHandleCallAU.
Section Operation.
Context {rc:runConstT}.
Variable RESV:list (Z*Z).
#[local] Abbreviation room13 := (B.room13).
#[local] Abbreviation hs13 := (B.hs13).
#[local] Abbreviation hn13 := (B.hn13).
#[local] Abbreviation hn13_z := (B.hn13_z).
#[local] Abbreviation hn13_nz := (B.hn13_nz).
#[local] Abbreviation ctx13 := (B.ctx13 RESV).
#[local] Abbreviation hn_num13 := (B.hn_num13 RESV).
#[local] Abbreviation rng_hn13 := (B.rng_hn13 RESV).
#[local] Abbreviation post13 := (B.post13 LR HP AI).
#[local] Abbreviation minvc_glob13 := (B.minvc_glob13 LR HP AI).
#[local] Abbreviation minvc_meminv13 := (B.minvc_meminv13 LR HP AI).
#[local] Abbreviation rs_post13 := (B.rs_post13 LR HP AI).
#[local] Abbreviation wd_post13 := (B.wd_post13 LR HP AI).
#[local] Abbreviation presFA_trans13 := (B.presFA_trans13 AI).
Variable close:DriverCloseSiteA.close_spec RESV.
  Theorem operation_13 : DriverAstrOperationsAU.operation RESV 13%N.
  Proof.
    unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    lazymatch goal with
    | |- _ _ ?stage _ _ _ => change stage with
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_reset_r2
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV)
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD psa_so set_so_psa d)
    end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_reset_r2.
    rewrite <- sa13_entry_arm.
    assert (CTX : ctx13 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num13 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn13 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAUS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv13 _ _ _ _ _ _ MC0)).
    destruct (DriverAstrResetEntryAU.store RESV F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room13 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply B.implMDA_prefix13. unfold arm_regsSAU.
    eapply (sa13_s0 FR fc (ac_s1 F) _ RNG w0 m); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
     
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) (winArmSAU F FB) m m1 XK PR01
      (minvc_glob13 _ _ _ _ _ _ MC1)) as KIT1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ KIT1) as [[_ [_ LOC1]] _].
    eapply B.implMDA_bindD13.
    { eapply (DriverAstrResetEntryAU.want RESV close F FB RNG d s m1 sv);
        [exact CTX|exact S1|exact RM0|exact (conj LOC1 KIT1)|exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post13 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans13 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply B.implMDA_prefix13. unfold arm_regsSAU.
    eapply (sa13_s1 FR2 fc2 _ RNG2 pv m2); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (B.implMDA_run13 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post13 F FB RNG RNG2 d d2 s2 m m2 sv hw2 _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR02| exact RM2| lia].
    -  
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER.
      cbv beta iota zeta.
      eapply B.implMDA_seq13.
      { eapply (DriverAstrResetResultAU.reset RESV F FB RNG2 d d2 s2 m2 c2 sv hw2 slot hnv z ds ds' zr pv);
          [exact CTX| exact S2| exact RM2| exact FRM2| exact WRES| exact ER]. }
      intros ms3 PO3. unfold rs_post13 in PO3.
      destruct PO3 as (fc3 & m3 & c3 & RT3 & FRM3 & RCR & PR3 & S3 & SRC3 & RM3 & AD3 & STAT).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (presFA_trans13 _ _ _ _ _ PR02 PR3) as PR03.
       
      eapply (B.implMDA_pure13 RNG2 _ (fun d0 : DS => (tt, hs13 d0 slot (zr_strm zr) ds' (hn13 (zr_rc zr) hnv))));
        [intros s0; reflexivity|].
      cbn [fst snd]. cbv beta.
      pose proof S3 as (FPA3 & MC3 & (_ & HNC) & _). pose proof (minvc_meminv13 _ _ _ _ _ _ MC3) as MEMI3.
      pose proof SRC3 as (PVP & HWE & _ & HNR & _). rewrite HWE in HNC.
      apply B.implMDA_prefix13. unfold arm_regsSAU.
      eapply (sa13_s2 FR3 fc3 (ac_s1 F) _ RNG2 (zr_rc zr) hnv pv m3);
        [exact S0|exact SB|exact S8|exact RCR|exact HNR|exact MEMI3|exact HNC|exact (rng_hn13 F FB sv RNG2 CTX FPA3)| |].
      + intros nz. apply ExecF.evtF_done. rewrite (hn13_nz _ _ nz).
        eapply (DriverAstrResetRouteAU.tail13 RESV F FB RNG RNG2 d _ s2 m m3 sv hw2 _ _ (zr_rc zr) (zs_adler (zr_strm zr)) pv);
          [exact CTX|reflexivity|reflexivity|exact FK2|exists c3;exact S3|exact FRM3|exact RCR|exact PR03|exact RM3|exact AD3].
      + intros zero. eapply ExecF.evtF_cut.
        { eapply (DriverAstrResetHandleAU.call RESV F FB RNG2 d d2 s2 m3 c3 sv hw2 slot hnv (zr_strm zr) ds' pv (zr_rc zr) (zs_adler (zr_strm zr)));
            [exact CTX|exact S3|exact SRC3|exact RM3|exact AD3|exact (STAT zero)]. }
        intros ms (mj & a0j & retj & statej & presj & roomj & adlerj).
        destruct retj as (ra_j & t0j & t1j & t2j & a1j & a2j & a3j & a4j & a5j & a6j & a7j & t3j & t4j & t5j & t6j & fr_j & ->).
        apply ExecF.evtF_done. rewrite (hn13_z _ _ zero).
        eapply (DriverAstrResetRouteAU.tail13 RESV F FB RNG RNG2 d _ s2 m mj sv hw2 _ _ (zr_rc zr) (zs_adler (zr_strm zr)) pv);
          [exact CTX|reflexivity|reflexivity|exact FK2|exact statej|exact FRM3|exact RCR|exact (presFA_trans13 _ _ _ _ _ PR03 presj)|exact roomj|exact adlerj].
  Qed.
End Operation.
