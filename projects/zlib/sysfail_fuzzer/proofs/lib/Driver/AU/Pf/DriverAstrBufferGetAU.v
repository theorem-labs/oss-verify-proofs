(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrQueryAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU SAU_A37_wdefs.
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
Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Lemma get_handle : BufferContractAU.get_handle resv librep hp AI.
  Proof.
    intros F FB RNG d0 d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc CTX ST RM FRM.
    destruct CTX as (AOK & ESP & BK & F64 & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI & CAP).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & _).
    assert (LE : d_pc d <= d_fe d) by (destruct MF; lia).
    assert (LP : 0 < zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF); exact (proj2 ROOM0)).
    pose proof (SAU_A54_cl.v_below_s1_54 F AOK ESP) as VB.
    assert (LRm : exists ps LA LBL, librep m d ps LA LBL).
    {  
      destruct MC as (LA & LBL & errv & MO).
      pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
      do 3 eexists. exact LR. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.mHG37.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (DriverAstrQueryAU.handle (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ (ac_s1 F)).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact LP.
      - cbn. tauto.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia. }
     
    intros [w d'] s' RNG' ms' (FK & PO).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_postSAU in PO.
    cbn [fst snd] in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    cbn [fst snd] in *. subst s' d'.
    assert (RPC : ret_pc (wz SA37_RET_HGET) = wz SA37_RET_HGET) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (MF1 : mfSA 0 d (sd_pc d pc1)) by exact (SAU_A54_cl.mf_pc1_54 d LE).
    assert (DI1 : dinv (sd_pc d pc1)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _); [| exact LE| exact DI].
      unfold pc1. rewrite SAU_A54_cl.hg_next54. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep. }
    assert (FPA' : fpA F RNG').
    { first [change (fpA (arm_ctxA F FB) RNG') | idtac].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA]. }
    assert (DF' : dframeA F FB lo mid sv m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      change (V_A (arm_ctxA F FB)) with (V_A F). cbn [disjoint_from fst snd].
      repeat (split; [lia|]); exact I. }
    assert (DK' : dfkA FB m') by exact (SAU_A54_cl.dfk_client54 librep hp AI F FB RNG d s m m' c AOK BK MC DK PRW).
    assert (PR' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact PRW]. intros a H. unfold winArmSAU. right. exact H. }
    assert (RM : BufferContractAU.room37 d0 0 (sd_pc d pc1)).
    { split; [exact ROOM0|]. split; [exact GZR0|]. split.
      - exact (ArmKitPA.mf_transA 0 0 d0 d _ MF MF1 ltac:(lia) ltac:(lia)).
      - exact (conj DI1 CAP). }
    unfold BufferContractAU.hg_post37. cbn [fst snd]. split; [exact FK|].
    destruct w as [[i e]|]; cbn [fst] in EMS, A0R, FOUND |- *.
    - destruct FOUND as (SL & EE & HK & HPN & HPV & PV0).
      destruct LRm as (ps & LA & LBL & LRm).
      destruct (GzEntA.gz_entA librep hp DriverAstrRepAU.kinds m d ps LA LBL i e LRm DI SL EE HK HPN)
        as ((g & HG) & HN).
      exists (nthN i (pws c) 0), fc, m', (set_pc c pc1).
      split; [rewrite EMS; unfold BufferContractAU.ret37, arm_regsSAU; do 16 eexists; reflexivity|].
      split; [exact FRM|]. split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|]. split; [exact RM|]. split; [exact A0R|]. exists g.
      unfold ShadowGzipHandle.source. split; [lia|]. split; [exact SL|]. split; [exact HN|].
      split; [exact HK|]. split; [exact HG|]. split; [rewrite SAU_A54_cl.hg_dh54; symmetry; exact EE|reflexivity].
    - exists 0, fc, m', (set_pc c pc1).
      split; [rewrite EMS; unfold BufferContractAU.ret37, arm_regsSAU; do 16 eexists; reflexivity|].
      split; [exact FRM|]. split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|]. split; [exact RM|]. split; [exact A0R|reflexivity].
  Qed.
End Buffer.
