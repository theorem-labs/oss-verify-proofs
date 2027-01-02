(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA DriverCloseSiteA DriverDispatchA DriverOperationsA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FdRunA FdOpenWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FdOperandsA SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LocalCursorA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Module B := SA_A37_proof.
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation mfSA := ArmKitPA.mfSA.
Local Open Scope Z_scope.
Section Open.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Theorem fd_open (native:DriverCloseSiteA.close_spec resv) : DriverOperationsA.operation resv 33%N.
 Proof.
  unfold DriverOperationsA.operation, arm_stmtSAx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
    OK EQ BK FP (c & MC) LEN DF DK DI ((PC & AC & OB) & PL) NB RSV -> -> FC CAP GZR EK.
  eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 33%N d));[intros;apply GzipModel.capped_step;[lia|apply CAP;lia]|].
  change (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 33%N) with (@SysArmsS.op_fd_open PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
  unfold SysArmsS.op_fd_open.
  set (b1:=U_u8.u8_val c (to_bytes (d_prog d))). set (p1:=U_u8.u8_pc c).
  set (d1:=sd_pc d p1). set (c1:=set_pc c p1).
  pose proof MC as (la & lb & er & _ & rel & _). pose proof (di_wf _ DI) as wf.
  eapply (B.implMDA_run_bind37 R _ _ d ((Z.to_N b1 mod 3)%N,d1)).
  { intros sx. exact (InputByteModel.choice_model hp 3 d c _ _ sx rel wf ltac:(discriminate)). }
  cbn [fst snd]. apply B.implMDA_prefix37.
  unfold arm_regsSA. change (SA_ARM_ENTRY 33%N) with FdOperandsA.entry.
  destruct (ProgramInputA.available lr hp AI F FB R d s m c OK EQ BK FP MC PL) as
    (V & PAY & MI & PRE & _ & _ & _ & _ & _ & LP & _ & VSH & PSH & VA & PA & _ & _ & _ & RV & RS & RP & RHS & _).
  pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as B1. fold b1 in B1.
  pose proof rel as (_ & _ & CP & _ & FE & _).
  assert (P1:d_pc d<=p1<=d_fe d) by (unfold p1;rewrite <-CP,<-FE;apply U_u8.u8_pc_mono;lia).
  eapply (FdOperandsA.first_read _ R (V_A F) c (to_bytes (d_prog d)) m);
    [exact V|exact PAY|exact MI|exact PRE|exact LP|exact VSH|exact PSH|exact VA|exact PA|exact RV|exact RS|exact RP|exact RHS|].
  intros m1 y11 y14 y15 VT1 PAY1 MI1 VSH1 PSH1 MU1 WM1.
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    F FB R d s m m1 c sv lo mid p1 0 OK EQ BK LEN MC DF DK ltac:(lia) P1 VT1
    ltac:(intros a OUT;apply MU1;unfold LocalCursorA.writes in OUT;cbn [outside] in *;tauto) WM1 MI1) as (MC1 & DF1 & DK1 & PR1).
  fold b1 p1 d1 c1 in MC1,VT1,DK1|-*. apply ExecF.evtF_done.
  set (b2:=U_u8.u8_val c1 (to_bytes (d_prog d1))). set (p2:=U_u8.u8_pc c1). set (d2:=sd_pc d1 p2). set (c2:=set_pc c1 p2).
  pose proof MC1 as (la1 & lb1 & er1 & _ & rel1 & wf1 & _).
  eapply (B.implMDA_run_bind37 R _ _ d1 (b2,d2)).
  { intros sx. exact (InputByteModel.raw_model hp d1 c1 _ _ sx rel1 wf1). }
  cbn [fst snd]. apply B.implMDA_prefix37.
  pose proof (U_u8.u8_val_range c1 (to_bytes (d_prog d1))) as B2. fold b2 in B2.
  pose proof rel1 as (_ & _ & CP1 & _ & FE1 & _).
  assert (P2:d_pc d1<=p2<=d_fe d1) by (unfold p2;rewrite <-CP1,<-FE1;apply U_u8.u8_pc_mono;pose proof (vw_cur _ wf1);lia).
  eapply (FdOperandsA.second_read _ R (V_A F) c1 (to_bytes (d_prog d1)) m1);
    [exact VT1|exact PAY1|exact MI1|exact (U_u8.u8_pre_next _ _ _ PRE)|exact LP|exact VSH1|exact PSH1|exact VA|exact PA|exact RV|exact RS|exact RP|exact RHS|].
  intros m2 z10 z11 z12 z13 z14 z15 VT2 PAY2 MI2 VSH2 PSH2 MU2 WM2.
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    F FB R d1 s m1 m2 c1 sv lo mid p2 0 OK EQ BK LEN MC1 DF1 DK1 ltac:(lia) P2 VT2
    ltac:(intros a OUT;apply MU2;unfold LocalCursorA.writes in OUT;cbn [outside] in *;tauto) WM2 MI2) as (MC2 & DF2 & DK2 & PR2).
  fold b2 p2 d2 c2 in MC2|-*. apply ExecF.evtF_done.
  assert (DI1:dinv d1) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI|pose proof (vw_cur _ wf);lia]).
  assert (DI2:dinv d2) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI1|pose proof (vw_cur _ wf1);lia]).
  assert (MF:mfSA 0 d d2) by (eapply (ArmKitPA.mf_transA 0 0 _ d1);[apply SA_A29_proof.mf_sd_pc29;[lia|exact P1]|apply SA_A29_proof.mf_sd_pc29;[lia|exact P2]|lia|lia]).
  assert (PR:presFA AI (arm_ctxA F FB) (winArmSA F FB) m m2) by (eapply B.presFA_trans37;eassumption).
  assert (RT:DriverRuntimeKitA.kit m2).
  { eapply (DriverDispatchA.exit_kit_keep _ _ m m2 EK PR);destruct MC2 as (la2 & lb2 & er2 & X);unfold A_minvA.MemInvAo in *;tauto. }
  set (flags:=SysArmsS.fd_open_flags (Z.of_N (Z.to_N b1 mod 3)) (Z.land b2 63)).
  eapply (B.implMDA_run_bind37 R _ _ d2 (d_t d2,d2));[intros;reflexivity|].
  cbn [fst snd]. fold flags.
  destruct (SysState.sysm_open (zt_sys (d_t d2)) 0 flags) as [[fd en] sy] eqn:OPEN.
  set (dx:=sd_t d2 (zt_set_errno (zt_set_sys (d_t d2) sy) en)).
  eapply (B.implMDA_run_bind37 R _ _ d2 (tt,dx));[intros;reflexivity|]. cbn [fst snd].
  eapply (FdRunA.call resv native F FB R d d2 s m m2 c2 sv b1 b2 fd en sy);
   [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC2|now exists lo,mid|exact DK2|exact DI2|exact PL|unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;unfold d2,d1;cbn;lia
   |unfold ARM_TICKS_MAX in AC;unfold GzCloseM.GZCLOSE_TICKS_S,d2,d1;cbn;lia|exact RSV|exact RT|exact FC|exact MF|exact PR|exact B1|exact B2|exact OPEN].
 Qed.
End Open.
