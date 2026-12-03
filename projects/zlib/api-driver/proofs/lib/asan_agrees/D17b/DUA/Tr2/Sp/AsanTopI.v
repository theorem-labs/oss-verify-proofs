(*                        (                 , I3; the     's order          ,           's brief          , cut       ):
   D17b/DUA/Tr2/Sp/AsanTopI.v, the r2 path of        's D17b/DUA/Sp/AsanTopI.v (11-15 names kept; ONLY j1_spine for now).
   EDITION 7 (made by                       from a config). THE INSTANCE OF SpineA: j1_spine proves the FROZEN
   hand-off statement Seg/A_TopSpine.A_TopSpine_stmt RESV (                     474c95db) by SpineA.spineA at THE
   instance: zstepD := z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa, the kills zkillD_def / zkillD_inf at
   (amallocD RESV) afreeD, the serializers ZArmsModel.ZSD / ZSI, AI := ASpMachI.AI_I, glob_shzA := GlobShzTopA.glob_shzTopA,
   exit_kitA := ASpMachI3.EKA, LIBA := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hpA.
   The laws: LL := ASpMachI.lawsI (at LibRepFullA.librepFullA, which converts to LIBA), IFA := ASpMachI.img_factsI,
   KD / KI / SD / SI / SR / SZ / SN := ASpMachI3's KD_I .. SN_I, NW := LibRepANoWin13.lr_ser_nowin13_A (at librepFullA),
   EKP := GlobShzTopA.ekit_presTopA AI_I aci_I_eq. The arms: I1's armk_I (         's ASpMachI4a / b / c) where wired;
   the fragments: I2's FT_I .. FX_I (         's ASpSegI) where present. Every other fragment / arm is a STUB: a Section
   Hypothesis typed WORD FOR WORD as SpineA's hypothesis at the instance (fragments FS_<F>, rows ST_Akk).
   ED.7 (the lockstep REPLACE of the placed ed.5         , with I1 ED.3 and I2 ED.3; built over                   ):
   I2:          's ASpSegI EDITION 3 (                                , STUBS 0) gives the 21 fragments with no stub.
   I1:          's EDITION 3 (ASpMachI4a                                 , ASpMachI4b                                 ,
   ASpMachI4c eb7b23e78fe21fef09b479ca5df68fa5, over ASpMachTac ed.2 9fa3efcfa475aab988f53442f641af85; STUBS 0: arm 20's INFW by
   the placed A_infwAllI, arm 27 by the placed MutI)
   gives all 28 arms by armk_I RESV (its arms 1 / 2 cite               's Zc/ZcCloseI e0eb9de303c389129dea9a21615bb7cc, ZCL_I).
   STUBS 0: j1_spine proves A_TopSpine.A_TopSpine_stmt RESV outright.
         `Require ASpMachI4a`'s closure loads in parts (two prereq sentences: ASpMachTac's Zd row tops, already in the closure).
               rule (b): j1_spine's `Proof using rc RESV.` (no stubs left).
         I1's 4c carries funext_dep (Zi/A_isyncA.isync_okA, arm 22's SYNC;             not a STOP).
   STUBS: 0
   STUB LIST: (none) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA LibRepANoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S01_T A_S02_R A_S03_L A_S04_FL A_S05_J
  A_S06_VOP A_S07_U0 A_S08_TD A_S09_E A_S10_SRE A_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_A00 A_A01 A_A02 A_A03 A_A04 A_A05 A_A06 A_A07 A_A08
  A_A09 A_A10 A_A11 A_A12 A_A13 A_A14 A_A15 A_A16 A_A17 A_A18 A_A19 A_A20 A_A21 A_A22 A_A23 A_A24 A_A25 A_A26 A_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI GlobShzTopA SpineA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReset2A4 ZdSetHeaderA3 ZdPrimeA5 ZdGetDictA2 ZdReadPfA ZdParamsA14 ZdParamsStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdTuneA3 ZdSetDictA14 ZdResetA7 ZdRead17A ZdStmtA ZdSetDictA15 ZdParamsA9 ZdDeflW4A ZdDeflW4TopGA ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpSegI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_TopSpine.   (* the frozen hand-off statement *)
Open Scope Z_scope.

Section J1.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation EKA := ASpMachI3.EKA.
  #[local] Abbreviation LIBA := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).


  (** THE HAND-OFF: target_run's contract at THE instance (                    , frozen         ) *)
  Theorem j1_spine : A_TopSpine.A_TopSpine_stmt RESV.
  Proof using rc RESV .
    unfold A_TopSpine.A_TopSpine_stmt.
    (* SpineA.spineA's 60 premises in its Section order: 11 laws, 21 fragments, 28 arms *)
    eapply SpineA.spineA;
      [ exact ASpMachI.lawsI
      | exact ASpMachI.img_factsI
      | exact (ASpMachI3.KD_I RESV)
      | exact (ASpMachI3.KI_I RESV)
      | exact ASpMachI3.SD_I
      | exact ASpMachI3.SI_I
      | exact ASpMachI3.SR_I
      | exact ASpMachI3.SZ_I
      | exact ASpMachI3.SN_I
      | exact LibRepANoWin13.lr_ser_nowin13_A
      | exact (GlobShzTopA.ekit_presTopA ASpMachI.AI_I ASpMachI.aci_I_eq)
      | (eapply ASpSegI.FT_I; assumption)
      | (eapply ASpSegI.FRR_I; assumption)
      | (eapply ASpSegI.FL0x_I; assumption)
      | (eapply ASpSegI.FL0_I; assumption)
      | (eapply ASpSegI.FFL_I; [ exact (ASpMachI4a.arm0_I RESV) | exact (ASpMachI4a.arm1_I RESV) | exact (ASpMachI4a.arm2_I RESV) | exact (ASpMachI4a.arm3_I RESV) | exact (ASpMachI4a.arm4_I RESV) | exact (ASpMachI4a.arm5_I RESV) | exact (ASpMachI4a.arm6_I RESV) | exact (ASpMachI4a.arm7_I RESV) | exact (ASpMachI4a.arm8_I RESV) | exact (ASpMachI4a.arm9_I RESV) | exact (ASpMachI4b.arm10_I RESV) | exact (ASpMachI4b.arm11_I RESV) | exact (ASpMachI4b.arm12_I RESV) | exact (ASpMachI4b.arm13_I RESV) | exact (ASpMachI4b.arm14_I RESV) | exact (ASpMachI4b.arm15_I RESV) | exact (ASpMachI4b.arm16_I RESV) | exact (ASpMachI4b.arm17_I RESV) | exact (ASpMachI4b.arm18_I RESV) | exact (ASpMachI4c.arm19_I RESV) | exact (ASpMachI4c.arm20_I RESV) | exact (ASpMachI4c.arm21_I RESV) | exact (ASpMachI4c.arm22_I RESV) | exact (ASpMachI4c.arm23_I RESV) | exact (ASpMachI4c.arm24_I RESV) | exact (ASpMachI4c.arm25_I RESV) | exact (ASpMachI4c.arm26_I RESV) | exact (ASpMachI4c.arm27_I RESV) ])
      | (eapply ASpSegI.FJ_I; assumption)
      | (eapply ASpSegI.FVOP_I; assumption)
      | (eapply ASpSegI.FU0_I; assumption)
      | (eapply ASpSegI.FTDh_I; assumption)
      | (eapply ASpSegI.FTDoh_I; assumption)
      | (eapply ASpSegI.FTD1_I; assumption)
      | (eapply ASpSegI.FTDit_I; assumption)
      | (eapply ASpSegI.FTDot_I; assumption)
      | (eapply ASpSegI.FTD2h_I; assumption)
      | (eapply ASpSegI.FTD2_I; assumption)
      | (eapply ASpSegI.FTD2t_I; assumption)
      | (eapply ASpSegI.FE0a_I; assumption)
      | (eapply ASpSegI.FE0_I; assumption)
      | (eapply ASpSegI.FS0_I; assumption)
      | (eapply ASpSegI.FRE_I; assumption)
      | (eapply ASpSegI.FX_I; assumption)
      | exact (ASpMachI4a.arm0_I RESV)
      | exact (ASpMachI4a.arm1_I RESV)
      | exact (ASpMachI4a.arm2_I RESV)
      | exact (ASpMachI4a.arm3_I RESV)
      | exact (ASpMachI4a.arm4_I RESV)
      | exact (ASpMachI4a.arm5_I RESV)
      | exact (ASpMachI4a.arm6_I RESV)
      | exact (ASpMachI4a.arm7_I RESV)
      | exact (ASpMachI4a.arm8_I RESV)
      | exact (ASpMachI4a.arm9_I RESV)
      | exact (ASpMachI4b.arm10_I RESV)
      | exact (ASpMachI4b.arm11_I RESV)
      | exact (ASpMachI4b.arm12_I RESV)
      | exact (ASpMachI4b.arm13_I RESV)
      | exact (ASpMachI4b.arm14_I RESV)
      | exact (ASpMachI4b.arm15_I RESV)
      | exact (ASpMachI4b.arm16_I RESV)
      | exact (ASpMachI4b.arm17_I RESV)
      | exact (ASpMachI4b.arm18_I RESV)
      | exact (ASpMachI4c.arm19_I RESV)
      | exact (ASpMachI4c.arm20_I RESV)
      | exact (ASpMachI4c.arm21_I RESV)
      | exact (ASpMachI4c.arm22_I RESV)
      | exact (ASpMachI4c.arm23_I RESV)
      | exact (ASpMachI4c.arm24_I RESV)
      | exact (ASpMachI4c.arm25_I RESV)
      | exact (ASpMachI4c.arm26_I RESV)
      | exact (ASpMachI4c.arm27_I RESV) ].
  Qed.
End J1.
