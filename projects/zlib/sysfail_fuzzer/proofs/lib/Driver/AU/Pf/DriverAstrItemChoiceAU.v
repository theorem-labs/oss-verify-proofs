(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrItemByteFrameAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSAU AFpZoneSAU LawsGlueA A_sitesA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ItemInputPostsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU ASpCloseSAU ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrItemByteFrameAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
Module U8:=U_u8.
Section Byte.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Lemma choice : forall F FB R0 d0 m0 sv w pv R d s m c bs s6 s8 s9 s10 s11 fc ms,
    ctx53 RESV F FB sv -> carry44 librep hp AI F FB R0 d0 m0 sv w pv R d s m c -> IO44 F R m bs -> frm0 fc ->
    ret53 F FB (wz 2) stage45 (wz (zlength bs)) s6 (wz pv) s8 s9 s10 s11 fc m ms ->
    implMDA R (DslPrimD.dsl_choice 17 d) s (byte_post librep hp AI F FB R0 d0 m0 sv w pv bs s8 s9 s10 s11) ms.
  Proof.
    intros until ms. intros (OK & ESP & BK & NS & RSV)
      (FK & (FP & MC & DF & DK) & PR & (AR & GR & MF & DI) & DH & HD) (BA & BY & LEN) FC
      (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    assert (POS:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact (proj2 AR)).
    pose proof MC as (LA & LB & er & _ & REL & WF & _). pose proof REL as (_ & _ & PC & _ & FE & _).
    set (b:=U8.u8_val c (to_bytes (d_prog d))). set (sel:=b mod 17).
    set (dx:=sd_pc d (U8.u8_pc c)). set (cx:=set_pc c (U8.u8_pc c)).
    assert (B:0<=b<256) by apply U8.u8_val_range.
    assert (SR:0<=sel<17) by (unfold sel;apply Z.mod_pos_bound;lia).
    assert (CS:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA 17 d=(Z.to_N sel,dx)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.u8_simA hp _ _ d c REL WF) as (UV & _).
      pose proof (SA_A28_proof.choice_state28A d c PC FE) as SD.
      change (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d)=dx) in SD. change (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d)=b) in UV.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d) as [bb dd]. cbn in SD. subst dd.
      cbn [fst] in UV. fold b in UV. rewrite UV. unfold sel. rewrite Z2N.inj_mod by lia. reflexivity. }
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run R _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA 17)). { intros;apply ArmKitM1SA.dsl_choice_runAg. }
    rewrite CS. unfold arm_regsSAU. eapply ItemWalkReadAU.read_byte. eapply (DriverAstrItemByteFrameAU.read_byte_frame F FB R d s m c sv);
      [exact OK|exact ESP|exact BK|exact NS|exact FP|exact MC|exact DF|exact DK|exact POS|].
    intros mx x1 x11 x12 x13 x14 x15 MCx DFx DKx PRx MU. apply ExecF.evtF_done.
    exists b,fc,mx,cx. split.
    { exists x1,t0,t1,t2,x11,x12,x13,x14,x15,a6,a7,t3,t4,t5,t6,FR. assert (RP:ret_pc (wz byte45)=wz byte45) by (apply bv_eq;vm_compute;reflexivity). rewrite RP. reflexivity. }
    split;[exact FC|]. split.
    - split;[exact FK|]. split;[exact (conj FP (conj MCx (conj DFx DKx)))|].
      split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact PR|exact PRx]|]. split.
      + split;[exact AR|]. split;[exact GR|]. split.
        * apply (ArmKitPA.mf_transA 0 0 d0 d dx MF);[|lia|lia]. unfold dx,U8.u8_pc. rewrite PC,FE. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A54_cl.mf_pc1_54. destruct MF;lia.
        * apply SA_A28_proof.dinv_sd_pc28A;[exact DI|exact (proj1 (SA_A28_proof.choice_pc28A d c PC FE WF))].
      + split;[exact DH|]. eapply keep_handle44;[exact HD|reflexivity|reflexivity].
    - split;[|split;[exact B|cbn [fst];rewrite Z2N.id by lia;reflexivity]]. split;[|exact (conj BY LEN)].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD;[exact BA|exact MU|]. unfold to_bytes;rewrite length_map;cbn [disjoint_from fst snd].
      assert (D:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io+32768<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;congruence).
      assert (V:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=V_A F) by (unfold actx_okA in OK;tauto).
      pose proof OK as (_ & LOWER & ST & _). pose proof (@ATOP_lo rc).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F OK)) as VB. unfold SAU_V_SIZE in VB.
      unfold ARM_STACK_A,SAU_DS_FRAME in *. intuition lia.
  Qed.
End Byte.
