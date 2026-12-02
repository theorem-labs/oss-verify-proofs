(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileReadChoiceAU DriverAstrFileReadGetAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FileReadModel FileReadSelection GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverCloseSiteA DriverDispatchA DriverOperationsA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileReadChoiceAU FileReadGetAU FileReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation mfSA := ArmKitPA.mfSA.
Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(dstate AsanCtrl.aptr zt zobj).
Section File.
 Context {rc:runConstT} (resv:list (Z*Z)).
 Theorem file_get (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 30%N.
 Proof.
  unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
    OK EQ BK FP (c & MC) LEN DF DK DI ((PC & AC & OB) & PL) NB RSV -> -> FC CAP GZR EK.
  eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 30%N d));[intros;apply GzipModel.capped_step;[lia|apply CAP;lia]|].
  set (b:=U_u8.u8_val c (to_bytes(d_prog d))). set (next:=U_u8.u8_pc c). set (d1:=sd_pc d next).
  pose proof MC as (la & lb & er & _ & rel & wf & _).
  destruct (FileReadSelection.input hp _ _ d c rel wf) as (kind & state).
  fold b next d1 in kind,state.
  eapply (B.implMDA_ext37 R _ (FileReadModel.effects30SA resv (zt_sys (d_t d)) (b mod 2+1) d1)).
  { intros sx. change (ZArmsModelSA.ZSTEPSA resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 30%N) with
      (@SysArmsS.op_file_get PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
    rewrite FileReadModel.file_get_choice30SA,kind,state. reflexivity. }
  apply B.implMDA_prefix37. eapply (DriverAstrFileReadChoiceAU.read F FB R d s m c sv);
    [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC|now exists lo,mid|exact DK|exact PL|].
  intros mx ret u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 inv frame fk pres. fold b next d1 in inv |- *.
  pose proof rel as (_ & _ & cp & _ & fe & _). pose proof (vw_cur _ wf) as cur.
  assert (bounds:d_pc d<=next<=d_fe d) by (unfold next;rewrite <-cp,<-fe;apply U_u8.u8_pc_mono;lia).
  apply ExecF.evtF_done.
  eapply (DriverAstrFileReadGetAU.run resv native F FB R d d1 s m mx (set_pc c next) sv (b mod 2+1));
   [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact inv|exact frame|exact fk|apply SA_A28_proof.dinv_sd_pc28A;[exact DI|lia]|exact PL|
    unfold d1;cbn;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|unfold d1,GzCloseM.GZCLOSE_TICKS_S;cbn;unfold ARM_TICKS_MAX in AC;lia|exact RSV|exact EK|exact FC|
    apply SA_A29_proof.mf_sd_pc29;[lia|exact bounds]|exact pres|unfold DslZlib.K_RAW,DslZlib.K_ZBUF;pose proof (Z.mod_pos_bound b 2 ltac:(lia));lia|reflexivity].
 Qed.
End File.
