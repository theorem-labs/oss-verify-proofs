(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrObjectAU SnapshotModelAU SnapshotFrameAU DriverAstrSnapshotHeaderAU DriverAstrSnapshotLoopAU DriverAstrSnapshotNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts.
Module W := SnapshotWalkAU.
Module N := DriverAstrSnapshotNoteAU.
Module MD := SnapshotModelAU.
Module H := DriverAstrSnapshotHeaderAU.
Local Open Scope Z_scope.
Section Snapshot.
Context {rc : runConstT}.
Lemma snapshot resv (call : DriverAstrObjectAU.serialize) :
  SAU_V_stmts.V_snap_stmtSAU resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS DriverAstrRepAU.rep HP AI.
Proof.
  intros F K SPE R d st m slots sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 row idx extra x28 x29 x30 x31 FR fc SP FP (c & MC) SPR SI DC DI (_ & ROOM & _) FRM.
  destruct (DriverAstrSnapshotFactsAU.frame F K SPE R d st m c slots sv SP FP MC SPR SI)
    as (V & WF & REL & MI & ST & LO & HI & DEP & TOP & VR & RS & fmtc & trunc & prime & basis & tail).
  fold (MD.target resv). unfold DslRunD.dsl_snapD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.implMDA_pure_bindA || apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_getD.
  cbn [fst snd]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply (W.AU_tr_VSNH R _ (ac_sp F) (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F)) (V_A F) (ac_lo F) c);
    try eassumption;try solve [left;assumption|apply RS;lia|lia].
  all: try solve [replace (ac_sp F-16) with (ac_sp F+(-16)) by lia; apply RS;lia].
  intros m1 cs MU WM MI1 CELL ST1 SIZE. apply evtF_done.
  destruct (H.keep F K SPE R d st m m1 c slots sv SP FP MC SPR MU WM MI1) as (MC1 & SPR1 & PR1).
  destruct (H.encoding d c (ac_pay F) (ac_cfg F) REL WF) as (FMT & ARGS & REN & CALLS & LEN & BY).
  pose proof (H.word m1 _ _ cs CELL) as B.
  fold (H.line d). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.implMDA_bindDA.
  - eapply (N.note F K SPE R d st c m1 slots sv (ac_sp F-16) AddrAUS.d___str__32 H.FM.FMT_snap_digest (H.args d) (H.line d)
      [wz (W.liveA_count 0 (mv_h c))] (wz W.AU_TR_VSNR)); first [eassumption|lia|idtac].
    + clear TOP. close_ctxSAU F K SPE SP. Z.div_mod_to_equations;lia.
    + unfold zlength;cbn;lia.
  - intros [] d1 st1 R1 ms1 (FK1 & ED & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m2 & -> & FCTL & MI2 & SPR2 & PR2).
    cbn [fst snd] in ED, MI2. rewrite ret_pc_even by (vm_compute;first [split;congruence|reflexivity]).
    pose proof (DriverAstrSnapshotFactsAU.note_invariants F R1 K d st1 m2 (H.line d) DC DI) as AUX. rewrite <- ED in AUX. specialize (AUX MI2) as (DC' & DI' & SIZE').
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI DriverAstrRepAU.rep HP F R R1 R1 d1 st1 m2 (proj1 SP) MI2 FK1 FP) as FP'.
    pose proof (presFA_trans AI F _ _ _ _ PR1 PR2) as PR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.implMDA_bindDA.
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply W.AU_tr_VSNR. apply evtF_done.
      unfold DslPrimD.mrep. change (N.to_nat (DSL_HANDLES (DslRunD.dtD_limits (MD.target resv)))) with 16%nat.
      eapply (DriverAstrSnapshotLoopAU.loop call resv F K SPE slots sv R m 16 0 [] R1 d1 st1 m2);
        first [eassumption| simpl Z.of_nat;lia].
    + intros acc d2 st2 R2 ms2 POST. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply evtF_done. exact POST.
Qed.
End Snapshot.
