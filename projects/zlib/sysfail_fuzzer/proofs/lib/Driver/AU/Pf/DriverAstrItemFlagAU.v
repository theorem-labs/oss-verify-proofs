(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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

Section Flag.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Lemma flag : forall F FB R0 d0 m0 sv w pv R d s m c bs (b:Z) s8 s9 s10 s11 fc ms,
    ctx53 RESV F FB sv -> carry44 librep hp AI F FB R0 d0 m0 sv w pv R d s m c -> IO44 F R m bs -> 0<=b<256 -> frm0 fc ->
    ret53 F FB (wz 2) byte45 (wz b) (wz (zlength bs)) (wz pv) s8 s9 s10 s11 fc m ms ->
    implMDA R (DslPrimD.dsl_flag d) s (flag_post librep hp AI F FB R0 d0 m0 sv w pv bs (b mod 17) s8 s10 s11) ms.
  Proof.
    intros until ms. intros (OK & ESP & BK & NS & RSV)
      (FK & (FP & MC & (lo & mid & DF) & DK) & PR & (AR & GR & MF & DI) & DH & HD) (BA & BY & LEN) BYTE FC
      (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    assert (POS : 0 < zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF); exact (proj2 AR)).
    pose proof (vw_cur _ (di_wf _ DI)) as CUR.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & _ & REL & WF & _).
    destruct (ArmKitSimSA.flag_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & _ & _ & _ & _ & _ & EH & _).
    pose proof (ArmKitSimSA.flagDA_mf d ltac:(lia)) as MFx.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run R _ ArmKitSimSA.flagDA);[apply ArmKitSimSA.dsl_flag_runA|].
    unfold arm_regsSAU. eapply ItemWalkReadAU.flag;[exact BYTE|destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (la & lb & errv & MS);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MS;tauto|unfold fpA in FP;tauto|]. intros u1 u2. eapply ExecF.evtF_mono.
    - eapply (DriverAstrFlagAU.call F FB R d s m c sv lo mid);eassumption.
    - intros ms (x1 & x5 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & mx & -> & MCx & DFx & DKx & PRx & MU & WM).
      exists fc,mx,(flag_vmc c (to_bytes (d_prog d))). split.
      { exists x1,x5,t1,t2,x11,x12,x13,x14,x15,x16,x17,t3,t4,t5,t6,FR. assert (RP:ret_pc (wz flag45) = wz flag45) by (apply bv_eq;vm_compute;reflexivity). rewrite RP. reflexivity. }
      split;[exact FC|]. split.
      + split;[exact FK|]. split;[exact (conj FP (conj MCx (conj (ex_intro _ lo (ex_intro _ mid DFx)) DKx)))|].
        split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact PR|exact PRx]|].
        split;[split;[exact AR|];split;[exact GR|];split|].
        * change 0 with (0+0). eapply ArmKitPA.mf_transA;[exact MF|exact MFx|lia|lia].
        * apply ArmKitSimSA.flagDA_dinv;[exact DI|lia].
        * split;[now rewrite EH|]. eapply keep_handle44;[exact HD|exact EH|reflexivity].
      + split;[|exact (conj BY LEN)]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD;[exact BA|exact MU|].
        unfold DriverAstrFlagAU.changes. cbn [disjoint_from fst snd]. unfold to_bytes. rewrite length_map.
        pose proof OK as (_ & LOW & ST & _). assert (D:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io+32768<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;congruence).
        assert (V:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=V_A F) by (unfold actx_okA in OK;tauto).
        pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *. intuition lia.
  Qed.
End Flag.
