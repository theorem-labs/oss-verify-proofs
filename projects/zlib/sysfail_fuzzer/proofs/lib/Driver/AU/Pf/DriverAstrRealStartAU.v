(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealOutFrameAU DriverAstrRealHandleAU RealHandleEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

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

Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Module E := RealHandleEntryAU.
Section Start.
  Context {rc:runConstT}.
  Definition saved11 (F:actxA) := wz (V_A F).
  Lemma lookup k F FB RNG (d:DS) s m c (sv:list word) rcw
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) FR fc :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (dsl_hget Lz (E.kind k) d) s
      (fun r s' RNG' ms'=>DriverAstrRealHandleAU.post F FB RNG d s m c sv (E.kind k) (E.resume k) (wz 0) rcw s6 s7 s8 s9 s10 (saved11 F)
         (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       s6 s7 s8 s9 s10 (saved11 F) t3 t4 t5 t6) FR (wz (SAU_ARM_ENTRY (E.code k))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK ESP BK LEN FP MC DF DK DI LE LP FC.
    destruct (RealOutFrameAU.open_frame F FB sv m DF) as (w & FR0).
    pose proof (DriverAstrRealHandleAU.cell F FB RNG d s m c sv w OK ESP FP MC FR0) as (C & A8 & GEO & SH & R & HS).
    pose proof MC as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof OK as (A32 & LO & CAP & AB & HI & _). pose proof (@ATOP_lo rc) as AS0.
    apply BufferContractAU.implMDA_prefix37. rewrite E.address. unfold arm_regsSAU.
    eapply (E.walk k _ RNG (ac_s1 F) (V_A F) w);[reflexivity|unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *;lia|unfold SAU_DS_FRAME in *;lia|Z.div_mod_to_equations;lia|exact MI|exact C|exact R|].
    intros m1 MU WM MI1 C1. apply ExecF.evtF_done.
    destruct (DriverAstrStoreAU.real_store F FB RNG d s m m1 c OK ESP BK FP MC DK MU WM MI1) as (MC1 & DK1 & PR1).
    assert (DF1:RealOutFrameAU.frame F FB sv m1 (wz 0)).
    { eapply RealOutFrameAU.update;[exact LEN|exact FR0|exact MU|exact WM| | |exact C1];cbn [disjoint_from];lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply (DriverAstrRealHandleAU.get F FB RNG d s m1 c sv (E.kind k) (E.resume k) (wz 0) rcw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (saved11 F) t3 t4 t5 t6 FR fc);
        [destruct k;apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC1|exact DF1|exact DK1|exact DI|exact LE|exact LP|destruct k;cbn;tauto|exact FC]. }
    intros [h dx] sx Rx msx (FK & ES & ED & pv & fcx & mx & RT & F0 & FPx & MCx & DFx & DKx & PRx & REST).
    split;[exact FK|]. split;[exact ES|]. split;[exact ED|]. exists pv,fcx,mx.
    split;[exact RT|]. split;[exact F0|]. split;[exact FPx|]. split;[exact MCx|]. split;[exact DFx|]. split;[exact DKx|].
    split;[eapply BufferContractAU.presFA_trans37;[exact PR1|exact PRx]|exact REST].
  Qed.
End Start.
