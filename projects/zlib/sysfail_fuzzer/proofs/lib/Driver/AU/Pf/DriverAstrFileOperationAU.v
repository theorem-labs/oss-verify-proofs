(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileBindingsAU DriverAstrFileFillBranchAU DriverAstrFileNoteAU DriverAstrFileSourcesAU DriverAstrFileStackAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA A_u16f A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_take ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileHeapAU RealOutFrameAU RealHandleAU SAU_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileTakeModelA SA_A28_proof.
Module AKM:=ArmKitM1SA. Module O:=SA_A28_proof.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileBindingsAU FileNoteAU FileTakeAU FileBoundAU FileStackAU FileHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileHandleSpecAU FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation join := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileJoinAU.join29 librep hp AI DriverAstrFileBindingsAU.set_call DriverAstrFileBindingsAU.digest_call DriverAstrFileNoteAU.note_call).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileSourcesAU FileFillBranchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module AH:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.
Module AM:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module U8:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Theorem file_set {rc:runConstT} resv : DriverAstrOperationsAU.operation resv 29%N.
Proof.
  unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      OK ESP BK FP (c & MC) LEN DF DK DI ROOM NB RSV -> -> FRM FS GZ X.
  cbn [DslRunD.dtD_step DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
  unfold DslZlibDS.z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
  apply (AH.implMDA_run_bind R _ (fun d0:DS=>(d_t d0,d0)));[intros;reflexivity|]. cbn [fst snd].
  rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX _) (FS ltac:(lia))).
  change (ZArmsModelSA.ZSTEPSA resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 29%N) with (@SysArmsS.op_file_set PStateA aptrA psa_so set_so_psa). unfold SysArmsS.op_file_set.
  apply (AH.implMDA_run_bind R _ (AM.choiceDA 4));[intros;apply AKM.dsl_choice_runAg|].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC (proj2 ROOM))
    as (V & P & MI & PRE & ST & DEP & ATP & SEP & END & PL & SB & SV & PS & VR & PR & VI & RS & RI & FV & FVS & RPL & RPS & REL & WF).
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
  destruct (AM.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV0 & _).
  assert (UV:fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) = U8.u8_val c (to_bytes (d_prog d))) by exact UV0.
  set (b:=U8.u8_val c (to_bytes (d_prog d))) in *.
  set (pc:=U8.u8_pc c) in *.
  assert (CH:AM.choiceDA 4 d=((Z.to_N b mod 4)%N,sd_pc d pc)).
  { unfold AM.choiceDA. unfold pc. rewrite <- (SA_A29_proof.choice_state29A d c E3 E5).
    rewrite <- UV. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d);reflexivity. }
  rewrite CH;cbn [fst snd]. pose proof (U8.u8_val_range c (to_bytes (d_prog d))) as BR. fold b in BR.
  replace (Z.to_N b mod 4)%N with (Z.to_N (b mod 4)) by (rewrite Z2N.inj_mod by lia;reflexivity).
  assert (CTX:ctx29 F FB sv) by exact (conj OK (conj ESP (conj BK LEN))).
  assert (PC:d_pc d<=pc<=d_fe d).
  { unfold pc,U8.u8_pc. destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));pose proof (vw_cur _ WF);lia. }
  assert (RM:room29 d 0 (sd_pc d pc)) by exact (conj ROOM (conj GZ (SA_A29_proof.mf_sd_pc29 0 d pc ltac:(lia) PC))).
  assert (DI':dinv (sd_pc d pc)) by (apply SA_A28_proof.dinv_sd_pc28A; [exact DI|pose proof (vw_cur _ WF);lia]).
  rewrite <-OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.sa29_entry_arm. apply implMDA_prefix29j. unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.entry.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m);assumption. }
  intros ms (ra1 & b1 & b2 & b3 & b4 & b5 & m1 & -> & MU & WM & MI1 & VT & _).
  replace (ret_pc (wz SA29_BYTE)) with (wz SA29_BYTE) by (apply bv_eq;vm_compute;reflexivity).
  fold pc b in VT |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.mask;[exact BR|].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
   ltac:(operation_cell) ltac:(operation_cell) F FB R d s m m1 c sv lo mid pc 16 OK ESP BK LEN MC DF DK ltac:(lia) PC VT MU WM MI1)
    as (MC1 & DF1 & DK1 & PR1).
  assert (S1:st29c librep hp AI F FB R (sd_pc d pc) s m1 (set_pc c pc) sv) by exact (conj FP (conj MC1 (conj (ex_intro _ lo (ex_intro _ mid DF1)) DK1))).
  destruct (DriverAstrFileStackAU.cell F FB R (sd_pc d pc) s m1 (set_pc c pc) sv 112 CTX S1 ltac:(lia)) as (SR & AL & _ & WR & RG & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.clear_count;[exact SR|exact AL|exact MI1|exact WR|exact RG|].
  destruct (DriverAstrFileStackAU.store F FB R (sd_pc d pc) s m1 (set_pc c pc) sv 112 (wz 0) CTX S1 ltac:(lia)) as (S2 & PR2 & _).
  pose proof (presFA_trans29 AI _ _ _ _ _ PR1 PR2) as PRX.
  destruct (SA_A29_proof.mod4_cases29 b) as [EQ|[EQ|[EQ|EQ]]];rewrite EQ;cbn [Z.to_N N.eqb Pos.eqb].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.pick_0. apply ExecF.evtF_done. eapply DriverAstrFileSourcesAU.take29;first [exact CTX|exact S2|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact RM|exact FRM|exact PRX].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.pick_1. apply ExecF.evtF_done. eapply DriverAstrFileFillBranchAU.fill29;first [exact CTX|exact S2|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact RM|exact FRM|exact PRX].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.pick_2. apply ExecF.evtF_done. eapply DriverAstrFileSourcesAU.hget29 with (src:=2%N);first [exact CTX|exact S2|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact RM|exact DI'|exact FRM|exact PRX|left;reflexivity].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.pick_3. apply ExecF.evtF_done. eapply DriverAstrFileSourcesAU.hget29 with (src:=3%N);first [exact CTX|exact S2|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact RM|exact DI'|exact FRM|exact PRX|right;reflexivity].
Qed.
