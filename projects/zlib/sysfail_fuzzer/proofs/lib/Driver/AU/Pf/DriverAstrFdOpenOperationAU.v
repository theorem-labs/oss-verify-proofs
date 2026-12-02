(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFdRunAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverCloseSiteA DriverDispatchA DriverOperationsA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdRunAU FdOpenWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU RealOutFrameAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module B := BufferContractAU.
Local Notation wz := (Z_to_bv 64).
Local Ltac ret_to n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation mfSA := ArmKitPA.mfSA.
Local Open Scope Z_scope.
Section Open.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Theorem fd_open (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 33%N.
 Proof.
  unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
    OK EQ BK FP (c & MC) LEN DF DK DI ((PC & AC & OB) & PL) NB RSV -> -> FC CAP GZR EK.
  eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 33%N d));[intros;apply GzipModel.capped_step;[lia|apply CAP;lia]|].
  change (ZArmsModelSA.ZSTEPSA resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 33%N) with (@SysArmsS.op_fd_open PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
  unfold SysArmsS.op_fd_open.
  set (b1:=U_u8.u8_val c (to_bytes (d_prog d))). set (p1:=U_u8.u8_pc c).
  set (d1:=sd_pc d p1). set (c1:=set_pc c p1).
  pose proof MC as (la & lb & er & _ & rel & _). pose proof (di_wf _ DI) as wf.
  eapply (B.implMDA_run_bind37 R _ _ d ((Z.to_N b1 mod 3)%N,d1)).
  { intros sx. exact (InputByteModel.choice_model hp 3 d c _ _ sx rel wf ltac:(discriminate)). }
  cbn [fst snd]. apply B.implMDA_prefix37.
  unfold arm_regsSAU. change (SAU_ARM_ENTRY 33%N) with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdOpenWalkAU.entry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdOpenWalkAU.first_byte.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m (ex_intro _ lo (ex_intro _ mid DF))) as (hw & out).
  pose proof out as (lo0 & j0 & _ & cell & _).
  eapply EF.evtF_cut.
  { eapply (DriverAstrInputAU.read false F FB R d s m c sv hw);[exact OK|exact EQ|exact BK|exact FP|exact LEN|exact MC|now exists lo,mid|exact DK|exact cell|exact PL]. }
  intros ms1 (ra1 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & m1 & -> & P1 & B1 & MC1 & DF1 & DK1 & cell1 & PR1).
  cbn [DriverAstrInputAU.value DriverAstrInputAU.cursor] in *. fold b1 p1 d1 c1 in P1,B1,MC1|-*.
  ret_to OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdOpenWalkAU.ret_byte1. apply EF.evtF_done.
  set (b2:=U_u8.u8_val c1 (to_bytes (d_prog d1))). set (p2:=U_u8.u8_pc c1). set (d2:=sd_pc d1 p2). set (c2:=set_pc c1 p2).
  pose proof MC1 as (la1 & lb1 & er1 & _ & rel1 & wf1 & _).
  eapply (B.implMDA_run_bind37 R _ _ d1 (b2,d2)).
  { intros sx. exact (InputByteModel.raw_model hp d1 c1 _ _ sx rel1 wf1). }
  cbn [fst snd]. apply B.implMDA_prefix37. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdOpenWalkAU.second_byte.
  eapply EF.evtF_cut.
  { eapply (DriverAstrInputAU.read false F FB R d1 s m1 c1 sv hw);[exact OK|exact EQ|exact BK|exact FP|exact LEN|exact MC1|exact DF1|exact DK1|exact cell1|exact PL]. }
  intros ms2 (ra2 & u21 & u22 & u23 & u24 & u25 & u26 & u27 & m2 & -> & P2 & B2 & MC2 & DF2 & DK2 & cell2 & PR2).
  cbn [DriverAstrInputAU.value DriverAstrInputAU.cursor] in *. fold b2 p2 d2 c2 in P2,B2,MC2|-*. ret_to OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdOpenWalkAU.ret_byte2. apply EF.evtF_done.
  assert (DI1:dinv d1) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI|pose proof (vw_cur _ wf);lia]).
  assert (DI2:dinv d2) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI1|pose proof (vw_cur _ wf1);lia]).
  assert (MF:mfSA 0 d d2) by (eapply (ArmKitPA.mf_transA 0 0 _ d1);[apply SA_A29_proof.mf_sd_pc29;[lia|exact P1]|apply SA_A29_proof.mf_sd_pc29;[lia|exact P2]|lia|lia]).
  assert (PR:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2) by (eapply B.presFA_trans37;eassumption).
  assert (RT:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m2).
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m m2 EK PR);destruct MC2 as (la2 & lb2 & er2 & X);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in *;tauto. }
  set (flags:=SysArmsS.fd_open_flags (Z.of_N (Z.to_N b1 mod 3)) (Z.land b2 63)).
  eapply (B.implMDA_run_bind37 R _ _ d2 (d_t d2,d2));[intros;reflexivity|].
  cbn [fst snd]. fold flags.
  destruct (SysState.sysm_open (zt_sys (d_t d2)) 0 flags) as [[fd en] sy] eqn:OPEN.
  set (dx:=sd_t d2 (zt_set_errno (zt_set_sys (d_t d2) sy) en)).
  eapply (B.implMDA_run_bind37 R _ _ d2 (tt,dx));[intros;reflexivity|]. cbn [fst snd].
  eapply (DriverAstrFdRunAU.call resv native F FB R d d2 s m m2 c2 sv b1 b2 fd en sy);
   [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC2|exact DF2|exact DK2|exact DI2|exact PL|unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;unfold d2,d1;cbn;lia
   |unfold ARM_TICKS_MAX in AC;unfold GzCloseM.GZCLOSE_TICKS_S,d2,d1;cbn;lia|exact RSV|exact RT|exact FC|exact MF|exact PR|exact B1|exact B2|exact OPEN].
 Qed.
End Open.
