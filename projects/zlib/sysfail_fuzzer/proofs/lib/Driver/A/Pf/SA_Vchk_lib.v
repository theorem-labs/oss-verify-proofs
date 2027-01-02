(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section VchkLibSA.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Lemma chk_finishSA : forall F K SPE RNG k s sv m0 (ok : bool) (d3 : DS) st3 RNG3 ms3,
    spctx_okSA F K SPE -> fpA F RNG -> dconstSA K d3 ->
    chk_midSA librep hp AI F SPE RNG k s sv m0 (ok, d3) st3 RNG3 ms3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG3 ((if ok then DslPrimD.ret tt else chk_fail) d3) st3
      (vpostSA librep hp AI F SPE RNG k s sv m0) ms3.
  Proof.
    intros F K SPE RNG k s sv m0 ok d3 st3 RNG3 ms3 SP FP DC3
      (FK & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y19 & y20 & y27 & y28 & y29 & y30 & y31
       & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    cbn [fst snd] in MI3, NF3 |- *.
    destruct ok.
    -  
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done.
      split; [exact FK|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y19, y20, (Z_to_bv 64 1), y27, y28, y29, y30, y31, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    -  
      unfold chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
      apply ImplAKit.implMDA_ret.
      pose proof (proj1 SP) as AOK0.
      assert (FPR : fpA F RNG3) by (eapply (fpA_fpk_minv AI librep hp); [exact AOK0| exact MI3| exact FK| exact FP]).
      destruct MI3 as (c3 & MC3). apply MemInvAc_iff in MC3. destruct MC3 as (LA & LBL & errv & MO).
      close_ctxSA F K SPE SP.
      pose proof (minv_wfcA librep hp AI _ _ _ _ _ c3 LA LBL errv AOK MO) as WFC.
      pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                        & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
      pose proof FPR as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
      unfold SA_V_SIZE in VLO.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
      pose proof (vw_n_fail _ WF) as RFAIL.
      change (jregsSA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 (Z_to_bv 64 1) y27 y28 y29 y30 y31)
        with (lregs0Sj (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 (Z_to_bv 64 1) y27 y28 y29 y30 y31).
      eapply (SA_tr_TF RNG3 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) c3 m3 FR3 fc3);
        [ exact VIM | unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia | exact V | exact WFC | exact MEMI | exact FP6
        | rewrite E19; lia | ].
      intros m4 V4 MU4 WM4 MI4. apply ExecF.evtF_done.
      set (d4 := sd_failed (sd_n_fail d3 (d_n_fail d3 + 1)) true).
      assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 (fail_vmcSA c3)).
      { clear - REL. subst d4. unfold fail_vmcSA. vm_rel_fromA REL. }
      assert (WF4 : vm_wf d4).
      { assert (C4 : 0 <= d_n_fail d3 + 1 < 2^63) by lia.
        clear - WF C4. subst d4. destruct WF; constructor; dvcbnA; try assumption; lia. }
      assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 128, V_A F + 140)]).
      { constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]. }
      assert (CL : MemInvA librep hp AI F RNG3 d4 st3 m4 /\ sprivSA F SPE k s sv m4 /\ presFA AI F (winFSA F SPE) m3 m4).
      { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG3 d3 d4 st3 m3 m4
                  k s sv c3 (fail_vmcSA c3) LA LBL errv _ (ac_sp F - 16) SP MO SPR3 MU4 WM4 MI4);
          [ eapply stk_munchA; [exact STK| exact MU4| exact WM4| cbn; split; [lia| exact I]]
          | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V4 | exact REL4 | exact WF4 | reflexivity.. | first [exact GZB | exact (proj1 GZB)] ]. }
      destruct CL as (CL1 & CL2 & CL3).
      split; [exact FK|].
      exists y1, y5, y6, y7, (Z_to_bv 64 (mv_n_fail c3 + 1)), y11, y12, y13, y14, y15, y16, y17, y19, y20, (Z_to_bv 64 1),
             y27, y28, y29, y30, y31, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact CL1|]. split; [exact CL2|].
      eapply presFA_trans; [exact PR3| exact CL3].
  Qed.
End VchkLibSA.
