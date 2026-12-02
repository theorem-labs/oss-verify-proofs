(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameEntSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Section Stage.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis STAGE_IO44 : stage_siteSA_stmt.stage_siteSA_io_stmt librep hp AI.

  Lemma sa44_bytes : forall F FB R0 d0 m0 sv w pv R d s m c s6 s7 s8 s9 s10 s11 fc ms,
    ctx53 RESV F FB sv -> carry44 librep hp AI F FB R0 d0 m0 sv w pv R d s m c -> frm0 fc ->
    ret53 F FB (wz 2) SA44_RET_HGET (wz pv) s6 s7 s8 s9 s10 s11 fc m ms ->
    implMDA R (ZArmsD.stageD (St:=PStateA) (ptr:=aptrA) stage_siteSA_stmt.SC_IO_CAP_A K_RAW d) s
      (bytes_post44 librep hp AI F FB R0 d0 m0 sv w pv s6 s8 s9 s10 s11) ms.
  Proof using STAGE_IO44.
    intros until ms. intros (OK & ESP & BK & NS & RSV)
      (FK & (FP & MC & (lo & mid & DF) & DK) & PR0 & (AR & GR & MF & DI) & DH & HD) FC
      (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    assert (SB : sbufs_cellsA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO; tauto).
    destruct SB as ((junk & BUF) & _).
    pose proof OK as (AL32 & LOW & SZ & _).
    assert (POS : 0 < zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF); exact (proj2 AR)).
    apply A_zallocA.implMDA_prefix. unfold arm_regsSAU. eapply sa44_stage. apply ExecF.evtF_done.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (STAGE_IO44 (arm_ctxA F FB) R d s m c LA LBL err (ac_s1 F) junk FR fc);
        [exact SITE|exact FP|exact MO|exact DI|exact POS|exact BUF| | |].
      + change (ac_sp F - ARM_STACK_A + stage_siteSA_stmt.STAGE_DEPTH_A <= ac_s1 F).
        unfold ARM_STACK_A, SAU_DS_FRAME, stage_siteSA_stmt.STAGE_DEPTH_A in *. lia.
      + change (ac_s1 F <= ac_sp F - SAU_DS_FRAME). lia.
      + clear - ESP AL32. unfold SAU_DS_FRAME in ESP. Z.div_mod_to_equations. lia.
    - intros [bs dx] sx Rx msx (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & mx & cx & EQ & ES & LE & MOx & CH & CA & ED & PC & DIx & LEN & BY & BA & MU & WM & PR).
      subst msx sx. cbn [fst snd]. exists fc, mx, cx. split.
      { exists (wz SA44_RET_STAGE), y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR.
        assert (RET : ret_pc (wz SA44_RET_STAGE) = wz SA44_RET_STAGE) by (apply bv_eq; vm_compute; reflexivity).
        rewrite RET. reflexivity. }
      split; [exact FC|]. split.
      + split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_le_r _ _ _ _ FK LE)|]. split.
        { split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono; eassumption|]. split.
          - apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _)). now exists LA, LBL, err.
          - split.
            + exists lo, mid. eapply ArmFrameKitSA.dframeA_keepSA; [exact NS|exact DF|exact MU|exact WM|].
              pose proof MO as (_ & _ & _ & _ & _ & HP0 & _).
              assert (VT : V_A (arm_ctxA F FB) + SAU_V_SIZE <= ATOP) by (eapply A_sitesA.zV_top; eassumption).
              assert (IMG : AddrAUS.d_sc_io + 32768 <= AddrAUS.img_hi) by (vm_compute; congruence).
              assert (VI : AddrAUS.img_hi <= V_A (arm_ctxA F FB)) by (unfold actx_siteA in SITE; tauto).
              unfold stage_siteSA_stmt.stageWA. change (Z.of_N stage_siteSA_stmt.SC_IO_CAP_A) with 32768. cbn [disjoint_from fst snd].
              unfold SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *. lia.
            + exact (SAU_A53_sites.site_dfk53 librep hp AI F FB R d s m c mx OK MC DK PR). }
        split; [eapply ASpPresSAU.presFA_trans; [exact PR0|]; eapply ArmFrameKitSA.presFA_weakenSA; [|exact PR]; intros x X; right; exact X|].
        assert (EH : d_h dx = d_h d) by (rewrite ED; reflexivity).
        split.
        { split; [exact AR|]. split; [exact GR|]. split; [|exact DIx].
          replace 0 with (0+0) by reflexivity. eapply ArmKitPA.mf_transA; [exact MF| |lia|lia].
          apply ArmKitSimSA.prstep_mfA; [|pose proof (vw_cur _ (di_wf _ DI)); lia].
          exists (d_pc dx), (d_rng dx). split; [exact ED|]. split; [lia|]. intros _. exact (vw_rng _ (di_wf _ DIx)). }
        split; [now rewrite EH|]. eapply keep_handle44; eassumption.
      + exact (conj BA (conj BY LEN)).
  Qed.
End Stage.
