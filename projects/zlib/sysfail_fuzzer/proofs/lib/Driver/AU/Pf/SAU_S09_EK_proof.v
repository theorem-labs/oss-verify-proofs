(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a CalleeR6a AMemsetW AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_u32 ASpPresSAU A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_E0a_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep ITree Nodes Decode FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ASpPresSAU A_minvA ASpKitFSAU ASpCloseSAU ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU KillKeepSA ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU ArmFrameSAU AFpZoneSAU KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeListSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S09_E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA ArmStmtSAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface Stdio_kit StdioFiles F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitBSAU.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_S09_E_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S09_EK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import KeepDefsSAU.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Local Ltac zc := apply Z.leb_le; vm_compute; reflexivity.
 
Local Ltac csz := cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_E0a_walk.

 
 
 
Section EK0aSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  Local Ltac e0a_ctx F K SPE SP :=
    close_ctxSAU F K SPE SP; unfold ARM_STACK_A in *;
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ctx_factsSAU F K SPE SP) as (HLO & S1L & S47' & S16' & SAT);
    assert (RD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A = 4112) by reflexivity;
    pose proof (e0a_shSAU (ac_sp F) HLO ltac:(lia) S16') as (SH1 & SH2 & NZ1 & NZ2 & NZ3 & SHL & SHU);
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ws_imgSAU (ac_sp F) HLO ltac:(lia) S16') as DIMG;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ws_aboveSAU (ac_sp F) HLO ltac:(lia) S16') as DABV;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ws_bandSAU (ac_sp F) HLO ltac:(lia) S16') as DBND;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ws_midSAU (ac_sp F) HLO ltac:(lia) S16') as DMID;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.e0a_ws_blkSAU (ac_sp F) SAT ltac:(lia) S16') as DBLK;
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in DIMG.

  

  Lemma frag_E0a_keep_proofSAU : SAU_S09_EK.frag_E0a_keep_stmtSAU librep hp AI.
  Proof.
    unfold SAU_S09_EK.frag_E0a_keep_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC HK SL FRM.
     
    destruct MI as (c & LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                    & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & MREST).
    destruct (LR_EMPTY _ _ _ _ _ LR HK) as [-> DB0].
    destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                     & J1 & J2 & J3).
    destruct SL as ((armed & ARB & ARMC) & FAR & (ih & CIH)).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
     
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    e0a_ctx F K SPE SP.
    destruct (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof (al_top_speSAU F K SPE SP) as ATS.
    assert (HP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m)
      by (rewrite app_nil_r in HP; exact HP).
    pose proof SPR as (_ & SLOTS & _).
    pose proof (rw_cells_takeSAU _ _ _ 4 (rw_cells_skipSAU _ _ _ 25 SLOTS)) as SLW.
    unfold slotsSAU_cells, slotsSAU_list in SLW. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLW.
    destruct (proj1 SLI) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SWI & SDI & SOI & SII & _).
    rewrite SWI, SDI, SOI, SII in SLW. unfold SAU_SLOT_OFF in SLW.
    replace (ac_sp F + 24 + 200) with (ac_sp F + 224) in SLW by lia.
    assert (BASE : BaseSAU F RNG d st m).
    { exists errv. repeat (split; [assumption|]). exact SBUF. }
     
    change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    eapply (tr_E0aSAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F)
              (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 (A3 + 16)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (A1 + 16)) ih (zt_sys (d_t d))
              m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    1: exact ALO.
    1: rewrite RD; lia.
    1: exact S47'.
    1: exact S16'.
    1: exact STK.
    1: unfold stk_shz0 in *; rewrite RD;
         eapply (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ0]; unfold ARM_STACK_A; lia.
    1: exact SLW.
    1: exact C4.
    1: exact C3.
    1: exact C2.
    1: exact C1.
    1: exact CIH.
    1: apply shz0_shz; [lia| lia| exact SZI0].
    1: { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|]. split; [lia|].
         exists AddrAUS.d_ihdr, (AddrAUS.d_ihdr + 64). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
         change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
         eapply (shw_sub psegsAUS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)); [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia. }
    1: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng; eapply rng_sub; [exact FP4| zc| zc].
    1: exact SYSC.
    1: { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.sys_asan_ofSAU m RNG); [shelve | exact GLOB | exact FP4]. }
    1: exact RTC.
    1: exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.rt_imem_of_aheapSAU AI _ _ _ _ _ HP).
    1: exact MEMI.
    1: exact FP3.
    1: eapply rng_sub; [exact FP1| lia| lia].
    1: eapply rng_sub; [exact RS1| lia| lia].
     
    intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Z1 Z2 Z3 Z4 ZI SC' MU WM MI' ST' SZ'.
    apply ExecF.evtF_done.
    exists y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split; [| split; [| split]].
    -  
      exists c, LA.
      split.
      { unfold VAT in *. eapply rw_cells_munchD; [exact V| exact MU|]. rewrite vcells_size. apply DBLK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, V_A, SAU_V_OFF, VSIZE. lia. }
      split; [exact REL|].
      split; [destruct WF; constructor; dvcbnA; assumption|].
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.arena_chain_munchSAU; [exact CH| exact MU| exact WM|]. intros b Hb.
        assert (HbL : In b (ac_lb F ++ LA ++ [])) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        destruct (blkA_range AI _ _ _ F LA [] m b HP HbL) as (BK & _ & _). exact (DBLK _ _ BK). }
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.aheap_e0aSAU AI ACI_DSLC _ _ _ _ m m' (ac_sp F) HP0 MU WM ltac:(lia) ltac:(lia) S16')|].
      split.
      { split; [exists armed; split; [exact ARB| eapply rw_cells_munchD; [exact ARMC| exact MU| csz; apply DIMG; lia]]|].
        split; [eapply rw_cells_munchD; [exact FAR| exact MU| csz; apply DIMG; lia]|].
        split; [exact ZI|]. split; [exact Z4|]. split; [exact Z3|]. split; [exact Z2| exact Z1]. }
      split.
      { eapply shz0_munchA; [exact SHZV| exact MU|]. apply DBND.
        - rewrite shadow_of_div. pose proof (div8_bounds (V_A F)). unfold SHB. lia.
        - rewrite nshz_val by (unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia). rewrite !shadow_of_div.
          pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + SAU_V_SIZE - 1)).
          pose proof (div8_bounds (ac_sp F - 4112)). unfold SAU_V_SIZE in *. lia. }
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.base_e0aSAU AI GS_FRAME F K SPE RNG d st m m' LA [] SP HP BASE MU WM MI' ST' SZ' SC')|].
      eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl].
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.spriv_e0aSAU F K SPE s sv m m' SP SPR MU WM).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.pres_e0aSAU AI F K SPE RNG st LA [] m m' SP HP MU WM).
    -  
      intros (sa & CK & AOKK). exists sa. split; [| exact AOKK].
      eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
      apply DIMG; lia.
    Unshelve. destruct GLOB as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSYS & _) & _); exact GSYS.
  Qed.
End EK0aSAU.
Check (@frag_E0a_keep_proofSAU : forall (rc : runConstT) (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (hp : option zobj -> Z -> Prop) (AI : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface rc),
  (forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = []) ->
  (forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m') ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
  @SAU_S09_EK.frag_E0a_keep_stmtSAU rc librep hp AI).
Print Assumptions frag_E0a_keep_proofSAU.

 
 
 
Section ReleaseImportsK.
Import -(notations) DslBytes DslState DslRun.
Import -(notations) ZIface DeflateState InflateState.
Import -(notations) DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Nodes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Decode OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.
Open Scope Z_scope.


#[local] Abbreviation DSS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

 
Local Ltac cszSAU H := match type of H with context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in H end.
 
Local Ltac rkSAU KR := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; apply KR; cszSAU Hx; clear - Hx;
  unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, RAUXV_CELL, A_GOT_STDOUT, A_STDOUT_CONST,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in *; lia.
Section EK0SAU.
  Context {rc : runConstT}.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

  Hypothesis FISHZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ AI.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation rdk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

   
  Lemma astr_pres_keepSAU : forall LB SP (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    astr_okSAU m -> astr_okSAU m'.
  Proof.
    intros LB SP m m' P (sa & CK & AOKK). exists sa. split; [| exact AOKK].
    destruct ACI_DSLC as (iv & IN & L1 & L2). unfold A_DSLC_LO, A_DSLC_HI in L1, L2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact CK|]. intros x Hx. cszSAU Hx.
    destruct (P x ltac:(lia) ltac:(right; left; exists iv; split; [exact IN| lia])) as [E W].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption.
  Qed.

  Lemma e0_loop_keepSAU : forall ar LA F K SPE RNG (d : DSS) (st : PStateA) (m m0 : mem) c head s sv
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> unw_okSAU F SPE sv ->
    arena_chain psegsAUS m head ar LA -> head <> 0 ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    VAT psegsAUS m (V_A F) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0SAU m -> shz0 psegsAUS m (V_A F) SAU_V_SIZE -> BaseSAU F RNG d st m -> vhull_okA RNG m (V_A F) ->
    sprivSAU F SPE s sv m -> presFA AI F (winFSAU F SPE) m0 m -> (astr_okSAU m0 -> astr_okSAU m) -> frm0 fc ->
    ImplA.implMDA RNG (free_blocksD afreeD ar d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                   (fc' : bv 32) (m' : mem),
              ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 (Z_to_bv 64 (ac_cfg F)) x24
                                  y28 y29 y30 y31)
                       FR' (Z_to_bv 64 SAU_S0) fc' None m' (seg_rom psegsAUS)
              /\ frm0 fc' /\ snd r = d /\ FreedSAU hp AI F RNG' d st' m' /\ sprivSAU F SPE s sv m'
              /\ presFA AI F (winFSAU F SPE) m0 m' /\ (astr_okSAU m0 -> astr_okSAU m'))
      (MS (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 head) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24
                   x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.SAU_E0_BODY) fc None m (seg_rom psegsAUS)).
  Proof.
    induction ar as [|[p t] ar IH];
      intros LA F K SPE RNG d st m m0 c head s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc
        SP FP UW CH HNZ HP V REL WF AR S0 SZV BASE VHU SPR PR0 AK0 FRM.
    { destruct LA; cbn in CH; [exfalso; exact (HNZ CH)| contradiction]. }
    destruct LA as [|[[p' A] sz] LA']; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (Ep & Et & Eh & A0 & TR & next & CELLS & CH'). subst p' sz head.
    pose proof SP as (AOK & _).
    pose proof BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A t) (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, t). split; [reflexivity|].
      apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INH) as (NB & (ABK & N0 & ATP & A16) & RA & RSH & ASH & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    pose proof (@ATOP_hi rc) as AH.
    assert (SZA : u8ro psegsAUS m (shadow_of A) [Z_to_bv 8 0]).
    { pose proof (ASH 0 ltac:(lia) ltac:(lia)) as SB. rewrite Z.add_0_r, ArmKeepKitSAU.shad_shadow_of in SB.
      replace (8 * 0 + 8 <=? t) with true in SB by (symmetry; apply Z.leb_le; lia).
      pose proof (div8_bounds A) as D8.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.u8ro_byteSAU; [exact SB| rewrite shadow_of_div; unfold SHB; lia| rewrite shadow_of_div; unfold SHB; lia]. }
    assert (RSAU : ExecF.rng RNG (shadow_of A) 1).
    { rewrite <- ArmKeepKitSAU.shad_shadow_of. eapply ExecF.rng_sub'; [exact RSH|].
      unfold AsanEmbed.shlen. rewrite ?Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (RA16 : ExecF.rng RNG A 16) by (eapply ExecF.rng_sub'; [exact RA| lia]).
    assert (NR : 0 <= next < 2^64)
      by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.arena_head_rangeSAU AI m next ar LA' (ac_L F) RNG (psa_m st) _ CH' HP);
          intros b Hb; apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb).
     
    cbn [free_blocksD].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    change (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24
              x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.tr_E0_bodySAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) A next t m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31);
      [exact A16| lia| lia| exact CELLS| exact RA16| exact SZA| exact RSAU|].
    intros y11. apply ExecF.evtF_done. cbv beta.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.free_callSAU AI FISHZ F K SPE s sv RNG st m p A t _ (fun _ => free_blocksD afreeD ar) d _
              x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31 next FR fc
              SP FP UW SPR HP INH MEMI STK).
    intros st1 RNG1 m1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SOE LE MI1 ST1 PR1 KRB HP1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as ND.
    assert (ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)
                  = map to_ablock (ac_lb F ++ LA') ++ ac_fk F)
      by exact (GzFreeListSAU.lb_remove_midS p (ac_lb F) LA' A t (ac_fk F) ND).
    rewrite ELB in PR1, HP1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.free_keepSAU AI GS_FRAME ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                F K SPE RNG RNG1 d st st1 m m1 s sv c LA' next ar _ SP HP
                ltac:(intros b Hb; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left| right; exact Hb];
                      rewrite map_app in Hb |- *; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb];
                      [left; exact Hb| right; right; exact Hb])
                HP1 PR1 KRB MI1 ST1 SOE LE V S0 SZV BASE SPR CH' VHU)
      as (V1 & S01 & SZV1 & BASE1 & SPR1 & CH1 & PR1' & VHU1).
     
    assert (AK01 : astr_okSAU m0 -> astr_okSAU m1).
    { intros X. exact (astr_pres_keepSAU _ _ m m1 PR1 (AK0 X)). }
     
    cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.tr_E0_tailSAU RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) next m1 FR fc
             (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6);
      [exact NR| |].
    -  
      intros ->. apply ExecF.evtF_done. cbv beta.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA' as [|[[b' A'] sz'] LA'']; cbn in CH1; [contradiction| lia]].
      destruct LA' as [|x LA'']; [| cbn in CH1; contradiction]. rewrite app_nil_r in HP1.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [exact LE|].
      exists (Z_to_bv 64 SAU_TR_FREE_RA), t0, t1, t2, (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 0),
        t3, t4, t5, t6, FR, fc, m1.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR1| split; [eapply presFA_trans; [exact PR0| exact PR1']| exact AK01]]].
      exists c. split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP1|].
      split; [exact S01|]. split; [exact SZV1|]. split; [exact BASE1| exact VHU1].
    -  
      intros NZ. apply ExecF.evtF_done. cbv beta.
      eapply ImplAKit.implMDA_mono.
      { change (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next)
                  a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6)
          with (lregsSAU F SPE (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next)
                  (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6).
        eapply (IH LA' F K SPE RNG1 d st1 m1 m0 c next s sv); try eassumption.
        - exact (AFpZoneSAU.fpA_fpk_ok AI F RNG RNG1 RNG1 (psa_m st1) _ m1 AOK HP1 LE FP).
        - eapply presFA_trans; [exact PR0| exact PR1']. }
      cbv beta. intros r st' RNG' ms' (LE2 & REST). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans; [exact LE| exact LE2]| exact REST].
  Qed.

   
  Lemma frag_E0_keep_proofSAU : SAU_S09_EK.frag_E0_keep_stmtSAU hp AI.
  Proof.
    unfold SAU_S09_EK.frag_E0_keep_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP EN SPR SLI DC DINV UW FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & SZV & BASE & VHU).
    close_ctxSAU F K SPE SP.
    unfold ARM_STACK_A in ALS.
    destruct (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof FP as (_ & _ & _ & _ & _ & FP6 & _).
    assert (AR : 0 <= mv_arena c < 2^64).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.arena_head_rangeSAU AI m _ _ LA (ac_L F) RNG (psa_m st) _ CH HP). intros b Hb. apply in_or_app. left.
      apply in_map. apply in_or_app. right. exact Hb. }
    pose proof BASE as (_ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F)
                    ltac:(unfold LBa; rewrite app_nil_r; exact HP) ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadLemA.VAT_lengthsA _ _ _ V))]. }
    pose proof SPR as (_ & SLOTS & _).
    destruct (proj1 SLI) as (_ & _ & _ & _ & _ & _ & _ & _ & SCFG & _ & _ & _ & _ & _ & _ & _ & SVA & _).
    assert (SL96 : rw_cells psegsAUS m (ac_sp F + 96) [C8 (Z_to_bv 64 (ac_cfg F))]).
    { pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 9 SLOTS)) as R.
      unfold slotsSAU_cells, slotsSAU_list in R. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
      unfold SAU_SLOT_OFF in R. rewrite SCFG in R. replace (ac_sp F + 24 + 72) with (ac_sp F + 96) in R by lia. exact R. }
    assert (SL216 : rw_cells psegsAUS m (ac_sp F + 216) [C8 (Z_to_bv 64 (V_A F + 176))]).
    { pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 24 SLOTS)) as R.
      unfold slotsSAU_cells, slotsSAU_list in R. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
      unfold SAU_SLOT_OFF in R. rewrite SVA in R. replace (ac_sp F + 24 + 192) with (ac_sp F + 216) in R by lia. exact R. }
    unfold arena_releaseD. apply GzFreeStepSAU.gfs_getS. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
              x28 x29 x30 x31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S09_E_proof.tr_E0_headSAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_cfg F) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold V_A, SAU_V_OFF, VSIZE, SAU_V_SIZE in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1, 2: lia.
    1: eapply ExecF.rng_sub; [exact RS1| lia| lia].
    1: exact SL96.
    1: exact SL216.
    -  
      intros E0. apply ExecF.evtF_done. cbv beta. rewrite E0 in CH.
      destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| lia]. }
      destruct LA as [|x LA']; [| cbn in CH; contradiction]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x20, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| split; [apply presFA_refl| exact (fun X => X)]]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP|].
      split; [exact S0|]. split; [exact SZV|]. split; [exact BASE| exact VHU].
    -  
      intros N0. apply ExecF.evtF_done. cbv beta.
      change (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17
                x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31)
        with (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31).
      eapply (e0_loop_keepSAU (d_arena d) LA F K SPE RNG d st m m c (mv_arena c) s sv); try eassumption.
      all: first [apply presFA_refl| exact (fun X => X)].
  Qed.
End EK0SAU.
Check (@frag_E0_keep_proofSAU : forall (rc : runConstT) (hp : option zobj -> Z -> Prop) (AI : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface rc),
  (forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m') ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv) ->
  (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ rc AI) ->
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_S09_EK.frag_E0_keep_stmtSAU rc hp AI).
Print Assumptions frag_E0_keep_proofSAU.
End ReleaseImportsK.
