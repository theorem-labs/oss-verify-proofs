(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA SchedRepSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSAx GzCallInstSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Section Pre.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation AI := (@AInstanceFSA.AI_SA rc).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  #[local] Abbreviation GZPREA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SchedRepSA.sched_repSA zt zobj) rauxv_okA
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent)
       (fun tp : word => bv_unsigned tp + (-164)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP
       GzCallInstSA.gzc_rt_cellsA glob_shzSA atraces_okA
       (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).

  Lemma from_site (F : actxA) RNG (i : N) pv (d : DS) (s : PStateA) m (c : vmc) (LA LBL : list ablk3)
    (ra : word) (fc : bv 32) sp D TICKS :
    actx_siteA F -> fpA F RNG -> ArmStmtSAx.MemInvKcA librep hp AI F RNG i pv d s m c LA LBL ->
    LibBlkMapA.lbl_relA (d_blocks d) LBL -> dinv d -> d_alloc_n d + TICKS < 2^31 ->
    AMalloc_iface.aresv_ok (ac_L F) resv -> 0 < D -> ac_sp F - ARM_STACK_A + D <= sp <= ac_sp F ->
    sp + 16 < ABase.al_top (ac_L F) -> sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsAS m (Z_to_bv 64 ABase.ATP) -> GzCallInstSA.gzc_rt_cellsA m ->
    GZPREA D TICKS (ac_L F) RNG m s (hclr i d) (ac_lb F ++ LA) LBL (ac_fk F)
      ra (Z_to_bv 64 sp) (Z_to_bv 64 ABase.ATP) fc (ac_lo F) (ac_ab F).
  Proof.
    intros AOK FP MI blocks DI RMT RSV D0 [DLO DHI] TOP SP16 RA FC LOC RT.
    destruct MI as (errv & V & REL & WF & CH & SC & HP & LR & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & MEMI & ST & AUX
                    & RTC & SHZ & SHW & VSZ & GSZ & VH & PENV & EV & SYSC & rest).
    subst errv.
    destruct AOK as (A32 & ALO & AROOM & AAB & AB47 & AFR & INB & ATOPL & _ & _ & _ & _ & _ & _ & _ & _ & ATR).
    destruct FP as (FP1 & FP2 & FP3 & FP4 & _).
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    destruct (@GzArmCallSA.sys_below_atopA rc) as (SYSB & ATPB & ATPR & ATPE).
    pose proof GzArmCallSA.errno_apart_sysA as EAS. pose proof GzArmCallSA.errno_in_imgA as EIMG.
    assert (SPR : 0 <= sp < 2 ^ 64) by lia.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(lia))
      as [STL _].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_preA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_dpreA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_xpreA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.errno_pre.
    cbv beta.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit sp) by exact SPR.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)
      by exact ATPR.
    rewrite ATPE.
    split.
    -  
      split; [rewrite GzArmCallSA.gz_blocks_armA; exact HP|].
      split; [exact blocks|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split.
      { split; [exact SYSC|]. split; [exact STL|]. split; [lia|]. split; [exact MEMI|].
        split; [left; lia| lia]. }
      split.
      { split; [exact ERR|]. split; [left; lia| exact EAS]. }
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SchedRepSA.sched_repSA; exact AEF|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_PAGE; lia|].
      split; [exact MEMI|].
      split; [exact RT|].
      split; [exact GSZ|].
      split.
      { unfold stk_shz0 in *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m
          (ac_sp F - ARM_STACK_A) ARM_STACK_A (sp - D) D); [lia| lia| lia| lia| lia| exact SHZ]. }
      split.
      { unfold stk_shw in *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m
          (ac_sp F - ARM_STACK_A) ARM_STACK_A (sp - D) D); [lia| lia| lia| lia| lia| exact SHW]. }
      split.
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_fp0A. exact (conj FP1 (conj FP2 (conj FP3 FP4))). }
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)); [exact FP3| lia| lia].
    -  
      split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [exact (proj1 WA)|].
      split; [exact RMT|].
      split; [exact WC|].
      split; [exact IDS|].
      split; [exact TOP|].
      split; [exact ATR| exact RSV].
  Qed.
End Pre.
