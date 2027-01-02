(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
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

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_walk SA_A29_join.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof SA_A05_proof_2 BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Section Bounded.
 Context {rc:runConstT}.
 Theorem read_count : BND29_stmt librep hp AI.
 Proof.
   intros F FB R d0 d s m c sv rcw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
     (OK & ESP & BK & LEN) (FP & MC & (lo & mid & DF) & DK) (ROOM & GZ & MF) FRM.
   assert (LP:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact (proj2 ROOM)).
   pose proof (ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC LP) as IN.
   destruct IN as (V & P & MI & PRE & ST & H16 & ATP & SEP & END & PL & SHB0 & SHV & SHP & RV & RP & VI & RS & RI & RVC & RVS & RPC & RPS & REL & WF).
   set (bs:=to_bytes (d_prog d)) in *. set (pc:=u16_pc c bs). set (val:=u16_val c bs).
   destruct (SA_A05_proof_2.cursor16_model05 hp _ _ d c REL WF) as (MODEL & PC & VAL).
   fold bs pc val in MODEL,PC,VAL.
   assert (MODEL29:BoundedRunA.boundedDA SC_FILE d=(Z.to_N val,sd_pc d pc)).
   { unfold BoundedRunA.boundedDA;rewrite MODEL. change (((Z.to_N val mod 65537)%N,sd_pc d pc)=(Z.to_N val,sd_pc d pc)). rewrite N.mod_small by lia;reflexivity. }
   apply (implMDA_run29 R _ (BoundedRunA.boundedDA SC_FILE));[apply BoundedRunA.dsl_bounded_evalSA|]. rewrite MODEL29.
   unfold arm_regsSA. eapply ExecF.evtF_cut.
   { eapply (A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c bs (ac_lo F) m FR fc);assumption. }
   intros ms (ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & MU & WM & MI' & V' & _).
   fold pc val in V' |- *. replace (ret_pc (wz SA29_RET_U16)) with (wz SA29_RET_U16) by (apply bv_eq;vm_compute;reflexivity).
   destruct (LocalCursorA.advance librep hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mx c sv lo mid pc 16 OK ESP BK LEN MC DF DK ltac:(lia) PC V' MU WM MI')
      as (MC' & DF' & DK' & PR).
   apply ExecF.evtF_done. split;[apply AFpZone.fpk_refl|]. exists fc,mx,(set_pc c pc). split.
   { exists ra,t0,t1,t2,b1,b2,b3,b4,b5,b6,b7,t3,t4,t5,t6,FR. cbn [fst]. rewrite Z2N.id by lia. reflexivity. }
   split;[exact FRM|]. split;[exact (conj FP (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
   split;[exact PR|]. split.
   - exact (conj ROOM (conj GZ (ArmKitPA.mf_transA 0 0 _ _ _ MF (SA_A29_proof.mf_sd_pc29 0 d pc ltac:(lia) PC) ltac:(lia) ltac:(lia)))).
   - split;[cbn;lia|]. cbn [snd set_pc mv_rng]. destruct REL as (_ & _ & _ & _ & _ & REST). unfold vm_rel in *. tauto.
 Qed.
End Bounded.
