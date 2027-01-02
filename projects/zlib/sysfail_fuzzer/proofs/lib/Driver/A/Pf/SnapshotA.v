(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotKeepA SnapshotReturnA SnapshotModelA SnapshotFrameA SnapshotHeaderA SnapshotLoopA SnapshotNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ASpKitTDSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts.
Module W := SA_V2_SUB0_walk.
Module N := SnapshotNoteA.
Module MD := SnapshotModelA.
Module H := SnapshotHeaderA.
Local Open Scope Z_scope.
Section Snapshot.
Context {rc : runConstT}.
Lemma snapshot resv (call : MD.serialize) :
  SA_V_stmts.V_snap_stmtSA resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI.
Proof.
  intros F K SPE R d st m k slots sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc SP FP (c & MC) SPR SI DC DI (_ & ROOM & _) FRM.
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC SPR)
    as (V & WF & REL & MI & ST & SEP & DEP & VR & RS & prime & rest).
  fold (MD.target resv). unfold DslRunD.dsl_snapD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitTDSA.implMDA_pure_bindA || apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_getD.
  cbn [fst snd]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply (W.trSA_S1 R _ F SPE (ac_lo F) c);try eassumption;try solve [lia|right;lia].
  - replace (ac_sp F-16) with (ac_sp F+(-16)) by lia;apply RS;lia.
  - intros m1 MU WM MI1 B V1 ST1. apply evtF_done.
  destruct (SnapshotKeepA.keep F K SPE R d st m m1 c k slots sv None SP MC SPR ltac:(SnapshotReturnA.widen MU) WM MI1 V1 I) as (MC1 & SPR1 & PR1).
  destruct (H.encoding d c (ac_pay F) (ac_cfg F) REL WF) as (FMT & ARGS & REN & CALLS & LEN & BY).
  fold (H.line d). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitTDSA.implMDA_bindDA.
    + eapply (N.note F K SPE R d st c m1 k slots sv (ac_sp F-16) AddrAS.d___str__32 H.FM.FMT_snap_digest (H.args d) (H.line d)
      [wz (W.live_cntSA (mv_h c))] (wz W.SA_WS_R_HEAD)); first [eassumption|lia|idtac].
      * close_ctxSA F K SPE SP. Z.div_mod_to_equations;lia.
      * unfold zlength;cbn;lia.
    + intros [] d1 st1 R1 ms1 (FK1 & ED & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m2 & -> & FCTL & MI2 & SPR2 & PR2).
    cbn [fst snd] in ED, MI2. rewrite ret_pc_even by (vm_compute;first [split;congruence|reflexivity]).
    pose proof (MD.note_invariants F R1 K d st1 m2 (H.line d) DC DI) as AX. rewrite <- ED in AX. specialize (AX MI2) as (DC' & DI' & SIZE').
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minv AI LR HP F R R1 R1 d1 st1 m2 (proj1 SP) MI2 FK1 FP) as FP'.
    pose proof (presFA_trans AI F _ _ _ _ PR1 PR2) as PR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitTDSA.implMDA_bindDA.
      * apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply W.trSA_S2. apply evtF_done.
      unfold DslPrimD.mrep. change (N.to_nat (DSL_HANDLES (DslRunD.dtD_limits (MD.target resv)))) with 16%nat.
      replace (V_A F + 192) with (V_A F +192 +24*0) at 1 by lia.
      eapply (SnapshotLoopA.loop call resv F K SPE k slots sv R m 16 0 [] R1 d1 st1 m2);
        first [eassumption| simpl Z.of_nat;lia].
      * intros acc d2 st2 R2 ms2 POST. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. apply evtF_done. exact POST.
Qed.
End Snapshot.
