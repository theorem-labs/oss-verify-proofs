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

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzArmCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSAf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsSlotOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation rt := RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
Module G := GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
Section Runtime.
  Context {rc:runConstT}.
  Lemma frame : GzCallA.GZA_RT_FRAME psegsAS rt.
  Proof.
    unfold GzCallA.GZA_RT_FRAME. intros m m' lo sp H LA CHG.
    pose proof (@ATOP_range rc) as R.
    pose proof (G.gzc_chg_magree lo sp m m' CHG) as MG.
    assert (AO : MemRel.agree_out [(lo, sp - lo)] m m').
    { destruct CHG as [_ CH]. intros x NI. apply CH. cbn in NI. lia. }
    unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
                  match type of Ha with _ <= _ < ?B =>
                    let HB := fresh "HB" in assert (HB : B <= ATOP_MIN) by (vm_compute; discriminate); cbv beta; lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in let NI := fresh "NI" in intros x Hx NI;
              match type of Hx with _ <= _ < ?B =>
                let HB := fresh "HB" in assert (HB : B <= ATOP_MIN) by (vm_compute; discriminate);
                cbn in NI; lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
  Qed.
  Lemma pre_frame atr ares : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi
    (AMalloc_iface.AHEAP AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_errno_addrA G.gzc_RATPA rt G.gzc_glob_shzA atr ares.
  Proof.
    apply GzCallA.gz_call_preA_frame; [apply G.gzc_aheap_frameA|apply G.gzc_rauxv_frameA|apply G.gzc_sched_frameA|apply G.gzc_sys_frameA
      |apply G.gzc_errno_frameA|exact frame|apply G.gzc_glob_frameA|apply G.gzc_stksh_frameA|apply G.gzc_locale_frameA].
  Qed.
  Lemma shbase : GzCallA.GZA_RT_SHBASE psegsAS rt.
  Proof. intros m H. exact (proj1 H). Qed.
  Lemma heap : GzCallA.GZA_RT_HEAP (AMalloc_iface.AHEAP AI) (G.gzc_apresA AI) rt.
  Proof. intros L L' R R' s s' LB LB' LBc sp m m' H H' _ RT. exact (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ H H' RT). Qed.
  Lemma syswrite :
    GzCallA.GZA_RT_SWR G.gzc_psegsA (G.gzc_AHEAPA AI) G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_RATPA rt.
  Proof.
    unfold GzCallA.GZA_RT_SWR. intros L RNG s LBs m m' lo sp W tp H HH TP LA S47 MU WM WR. subst tp.
    pose proof (G.gzc_swr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (G.gzc_swr_outside AI L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (G.gzc_fr W) m m').
    { intros x NI. apply MU. apply G.gzc_fr_outside. exact NI. }
    unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
                  match type of Ha with ?Bl <= _ < ?Bd =>
                    exact (G.gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply G.gzc_outside_fr; apply OUT;
              match type of Hx with ?Bl <= _ < ?Bd =>
                exact (G.gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) x Hx) end
            | vm_compute; discriminate | vm_compute; discriminate ]).
  Qed.
End Runtime.
