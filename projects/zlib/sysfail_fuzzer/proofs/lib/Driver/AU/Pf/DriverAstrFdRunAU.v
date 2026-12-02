(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFdOpenCallAU DriverAstrFdReportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA FdHandleAU FdSlotAU FdInsertAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdPrintAU FdFilingAU FdOpenWalkAU GzipNoteAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.
Module W:=FdOpenWalkAU.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdOpenCallAU FdReportAU FdCloseWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Run.
 Context {rc:runConstT}.
 Variable resv : list (Z*Z).
 Lemma call (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) F FB R (d0 d:DS) s m0 m c sv (b1 b2 fd en:Z) sy
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m ->
  dinv d -> 0<zlength (d_prog d) -> d_out_bytes d+239<2^63 -> d_alloc_n d+1+GzCloseM.GZCLOSE_TICKS_S<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
  mfSA 0 d0 d -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> 0<=b1<256 -> 0<=b2<256 ->
  let acc:=(Z.to_N b1 mod 3)%N in let mask:=Z.land b2 63 in let flags:=SysArmsS.fd_open_flags (Z.of_N acc) mask in
  SysState.sysm_open (zt_sys (d_t d)) 0 flags=(fd,en,sy) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DriverAstrFdReportAU.finish resv acc mask fd en (sd_t d (zt_set_errno (zt_set_sys (d_t d) sy) en))) s
    (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ arm_postSAU lr hp AI F FB 33%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz b2) a1 a2 a3 a4 a5 a6 a7
      (wz b1) s7 s6 (wz (V_A F)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) FR (wz W.ret_byte2) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK EQ BK LEN FP MC DF DK DI PL OB AT RSV RT FC MF0 PR0 B1 B2 acc mask flags RUN.
  assert (ACC:Z.of_N acc=b1 mod 3) by (unfold acc;apply SU_A33_proof.choice_val33;lia).
  assert (AR:0<=Z.of_N acc<3) by (rewrite ACC;apply Z.mod_pos_bound;lia).
  pose proof (SU_A33_proof.land63_range33 b2 ltac:(lia)) as BM;fold mask in BM.
  pose proof (SU_A33_proof.flags_range33 _ _ AR BM) as FRANGE;fold flags in FRANGE.
  pose proof (SU_A33_proof.sysm_open_r33 _ _ _ _ _ RUN) as (RR & ER & GOOD).
  destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) MC) as (la & lb & er & MO).
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CE & _ & MI & _ & _ & _ & _ & _ & _ & GS & _).
  pose proof GS as (_ & G & _). destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SH & _).
  pose proof FP as (_ & _ & RI & RS & _). destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdCloseWalkAU.errno_ranges R RI RS) as [RE RSH].
  apply B.implMDA_prefix37. unfold arm_regsSAU. eapply W.open_args;[exact B1|exact B2|exact RE|exact RSH|exact SH|exact CE|exact MI|].
  intros mz y11 y12 y13 EZ MU WM MIz.
  destruct (DriverAstrFdOpenCallAU.zero F FB R d s m mz c sv OK EQ BK LEN FP MC DF DK MU WM MIz EZ) as (MCz & DFz & DKz & PRz).
  set (dz:=sd_t d (zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) 0)) in *.
  rewrite <-ACC. fold mask flags.
  eapply ExecF.evtF_cut.
  { eapply (DriverAstrFdOpenCallAU.call F FB R dz s mz c sv flags fd en sy);
     [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MCz|exact DFz|exact DKz|exact EZ|lia|exact RUN]. }
  intros ms (mx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & -> & MCx & DFx & DKx & PRx & EX).
  set (dx:=sd_t d (zt_set_errno (zt_set_sys (d_t d) sy) en)) in *.
  change (MemInvAc lr hp AI (arm_ctxA F FB) R dx s mx c) in MCx.
  assert (DIx:dinv dx) by (apply GzipModel.dinv_set_target;exact DI).
  assert (MFx:mfSA 0 d0 dx) by (apply GzipModel.mf_set_target;exact MF0).
  assert (PR:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx) by (eapply B.presFA_trans37;eassumption).
  assert (PR0x:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx) by (eapply B.presFA_trans37;[exact PR0|exact PR]).
  assert (GX:glob_shzSAU mx) by (destruct MCx as (la' & lb' & e' & X);unfold MemInvAo in *;tauto).
  assert (RTx:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;eassumption).
  replace (ret_pc (wz W.ret_open)) with (wz W.ret_open) by (apply bv_eq;vm_compute;reflexivity).
  destruct RR as [BAD|OKFD].
  - subst fd. pose proof GX as (_ & G' & _). destruct G' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SX & _).
    eapply W.failure;[exact ER|exact RE|exact RSH|exact SX|exact EX|]. apply ExecF.evtF_done.
    eapply (DriverAstrFdReportAU.report resv native F FB R d0 dx s m0 mx c sv acc mask (-1) en);
      [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MCx|exact DFx|exact DKx|exact DIx|exact PL|exact OB|exact AT
      |exact RSV|exact RTx|exact FC|exact MFx|exact PR0x|lia|exact BM|exact ER|now left].
  - assert (FD:0<=fd<128) by (unfold FD_BASE,NFD in OKFD;lia).
    eapply W.success;[exact FD|]. apply ExecF.evtF_done.
    assert (C:(fd<?0)=false) by (apply Z.ltb_ge;lia).
    pose proof (DriverAstrFdReportAU.report resv native F FB R d0 dx s m0 mx c sv acc mask fd en) as POST.
    cbv zeta in POST. rewrite C in POST. eapply POST;
      [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MCx|exact DFx|exact DKx|exact DIx|exact PL|exact OB|exact AT
      |exact RSV|exact RTx|exact FC|exact MFx|exact PR0x|lia|exact BM|exact ER|now right].
 Qed.
End Run.
