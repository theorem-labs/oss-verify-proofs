(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
#[local] Abbreviation footprint := ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Section VchkLibSAU.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

  Definition chk_midSAU (F : actxA) (SPE : Z) (RNG : footprint) (s : trslotsSAU) (sv : svregsSAU) (m0 : mem)
      (r : bool * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word)
              (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
               FR' (wz (if fst r then SAU_JOIN else SAU_FAIL_TAIL)) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE s sv m' /\ PRES F SPE m0 m'
      /\ d_n_fail (snd r) + 2 < 2^63.

  Lemma chk_finishSAU : forall F K SPE RNG s sv m0 (ok : bool) (d3 : DS) st3 RNG3 ms3,
    spctx_okSAU F K SPE -> fpA F RNG -> dconstSAU K d3 ->
    chk_midSAU F SPE RNG s sv m0 (ok, d3) st3 RNG3 ms3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG3 ((if ok then DslPrimD.ret tt else chk_fail) d3) st3
      (vpostSAU librep hp AI F SPE RNG s sv m0) ms3.

  Proof.
    intros F K SPE RNG s sv m0 ok d3 st3 RNG3 ms3 SP FP DC3
      (FK & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y24 & y28 & y29 & y30 & y31
       & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    cbn [fst snd] in MI3, NF3 |- *.
    destruct ok.
    -  
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done.
      split; [exact FK|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y22, y24, y28, y29, y30, y31, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    -  
      unfold chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
      apply ImplAKit.implMDA_ret.
      pose proof (proj1 SP) as AOK0.
      assert (FPR : fpA F RNG3) by (eapply (fpA_fpk_minv AI librep hp); [exact AOK0| exact MI3| exact FK| exact FP]).
      destruct MI3 as (c3 & MC3). apply MemInvAc_iff in MC3. destruct MC3 as (LA & LBL & errv & MO).
      close_ctxSAU F K SPE SP.
      pose proof (minv_wfcA librep hp AI _ _ _ _ _ c3 LA LBL errv AOK MO) as WFC.
      pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                        & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
      pose proof FPR as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
      unfold SAU_V_SIZE in VLO.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
      pose proof (vw_n_fail _ WF) as RFAIL.
      eapply (VOP_failed_joinSAU RNG3 _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c3 m3 FR3 fc3);
        [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | rewrite E19; lia | exact V | exact WFC | exact MEMI | exact FP6 |].
      intros m4 val V4 MU4 WM4 MI4. apply ExecF.evtF_done.
      set (d4 := sd_failed (sd_n_fail d3 (d_n_fail d3 + 1)) true).
      assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 (vop_failSAU c3)).
      { clear - REL. subst d4. unfold vop_failSAU. vm_rel_fromA REL. }
      assert (WF4 : vm_wf d4).
      { assert (C4 : 0 <= d_n_fail d3 + 1 < 2^63) by lia.
        clear - WF C4. subst d4. destruct WF; constructor; dvcbnA; try assumption; lia. }
      assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 128, V_A F + 140)]).
      { constructor; [left; cbn; unfold SAU_V_SIZE; lia| constructor]. }
      assert (CL : MemInvA librep hp AI F RNG3 d4 st3 m4 /\ sprivSAU F SPE s sv m4 /\ presFA AI F (winFSAU F SPE) m3 m4).
      { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG3 d3 d4 st3 m3 m4
                  s sv c3 (vop_failSAU c3) LA LBL errv _ (ac_sp F - 16) SP MO SPR3 MU4 WM4 MI4);
          [ eapply stk_munchA; [exact STK| exact MU4| exact WM4| cbn; split; [lia| exact I]]
          | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V4 | exact REL4 | exact WF4 | reflexivity.. | first [exact GZB | exact (proj1 GZB)] ]. }
      destruct CL as (CL1 & CL2 & CL3).
      split; [exact FK|].
      exists y1, y5, y6, y7, val, y11, y12, y13, y14, y15, y16, y17, y20, y22, y24, y28, y29, y30, y31, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact CL1|]. split; [exact CL2|].
      eapply presFA_trans; [exact PR3| exact CL3].
  Qed.

Definition chk_backSAU F SPE (ok : bool) (ra x20 x22 x24 : word) : Prop :=
  forall (R' : footprint) (fr : bvmap 5 word) (fc : bv 32) (m : mem)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ExecF.evtF psegsAUS R'
      (fun ms => exists j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31,
        ms = MS (lregsSAU F SPE j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31)
                fr (wz (if ok then SAU_JOIN else SAU_FAIL_TAIL)) fc None m (seg_rom psegsAUS))
      (MS (lregsSAU F SPE ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6)
          fr (ret_pc ra) fc None m (seg_rom psegsAUS)).

Lemma chk_note_to_midSAU : forall F K SPE RNG (s : trslotsSAU) (sv : svregsSAU) (m0 m : mem)
  (d : DS) (st : PStateA) (c : vmc) (fmt line : list Z) (args : list PL.parg) A (ok : bool)
  (ra x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word)
  (fr : bvmap 5 word) (fc : bv 32),
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> presFA AI F (winFSAU F SPE) m0 m -> dconstSAU K d ->
  frm0 fc -> d_out_bytes d + 239 < 2^63 -> d_n_fail d + 2 < 2^63 ->
  SAU_VNoteSite.vnote_fmtSAU A fmt = true -> SAU_VNoteSite.vnote_argsSAU [x12;x13;x14;x15;x16;x17] args ->
  Printf_lines.renders fmt args line -> PL.fp_calls (length fmt) fmt args = [] ->
  1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
  chk_backSAU F SPE ok ra x20 x22 x24 ->
  ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (fun r st' R' ms' => dconstSAU K (snd r) /\ chk_midSAU F SPE RNG s sv m0 (ok,snd r) st' R' ms')
    (MS (lregsSAU F SPE ra x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        fr (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)).

Proof.
  intros F K SPE RNG s sv m0 m d st c fmt line args A ok ra x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc.
  intros SP FP MC SPR PRE DC FRM ROOM FAILROOM FF AA REND NOFP LEN CH BACK.
  close_ctxSAU F K SPE SP.
  pose proof MC as Parts. apply MemInvAc_iff in Parts. destruct Parts as (la & lbl & err & Parts).
  pose proof Parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & SW & _).
  unfold ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (HVNOTE (run_ctxSAU F) RNG d st m c fmt line args A (ac_sp F) []);
      try exact (run_ctx_siteSAU F K SPE SP); try exact (fpA_runSAU F K SPE RNG SP FP);
      try exact (minvc_to_runSAU librep hp AI F K SPE s sv RNG d st m c SP SPR MC);
      try assumption.
    + destruct SMF3 as (p & q & H & _ & _ & Hn & _). exists p; auto.
    + cbn [run_ctxSAU ac_sp]; lia.
    + cbn [run_ctxSAU ac_sp]. unfold zlength; cbn [length]; lia.
    + pose proof (proj2 (spctx_s1SAU F K SPE SP)) as NoteSPAlign. clear - NoteSPAlign. Z.div_mod_to_equations; lia.
    + cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
      split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; lia.
  - intros [[[] d'] st'] R' ms' POST. cbn [fst snd] in POST |- *.
    destruct POST as (KEEPF & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & FCTL & ED & MI' & PR' & MU & WM & FIX).
    cbn [snd] in ED, MI'.
    pose proof (minvc_from_runSAU librep hp AI F K SPE R' d' st' m m' _ (ac_sp F) SP ltac:(lia) ST SZ SW MU WM MI') as MC'.
    pose proof (presFA_from_runSAU AI F K SPE m m' (ac_sp F) SP ltac:(lia) PR' MU WM FIX) as FRAME.
    pose proof (sprivSAU_presFA AI F K SPE (winVA F) s sv m m' SP SPR FRAME (win_privSAU_winVA F K SPE SP)) as PRIVATE.
    assert (Pres : presFA AI F (winFSAU F SPE) m0 m').
    { eapply presFA_trans; [exact PRE|]. eapply presFA_weaken; [exact FRAME|].
      intros; apply winVA_winFSAU; assumption. }
    assert (Bounds : dconstSAU K d' /\ d_n_fail d' + 2 < 2^63).
    { rewrite ED. unfold SAU_VNoteSite.vnote_dSAU; cbv zeta. destruct (d_terse d).
      - split; assumption.
      - lazymatch goal with |- context [if ?test then _ else _] => destruct test end; split; assumption. }
    eapply ExecF.evtF_mono; [exact (BACK R' fr' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)|].
    intros ms (j1 & j5 & j6 & j7 & j10 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & ->).
    split; [exact (proj1 Bounds)|]. split; [exact KEEPF|].
    exists j1,j5,j6,j7,j10,j11,j12,j13,j14,j15,j16,j17,j20,j22,j24,j28,j29,j30,j31,fr',fc',m'.
    split; [reflexivity|]. split; [exact FCTL|]. split; [eexists; exact MC'|].
    split; [exact PRIVATE|]. split; [exact Pres|exact (proj2 Bounds)].
Qed.

End VchkLibSAU.
Print Assumptions chk_finishSAU.
Print Assumptions chk_note_to_midSAU.
