(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_head SAU_VOP_note_walk SAU_VOP_run_ctx SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_VOP_slots.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts.
Section ShortSAU.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

  Definition V_short_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    dconstSAU K d -> SegBaseSA.vroomA d -> frm0 fc -> d_fe d = d_pc d ->
    implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (SAU_V_stmts.vpostSAU librep hp AI F SPE RNG s sv m)
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          FR (wz SAU_VOP_HEAD) fc None m (seg_rom psegsAUS)).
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

  Lemma V_shortSAU : V_short_stmtSAU.
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLOTS DC ROOM FRM EQ.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSAU F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    unfold SAU_V_SIZE in VLO.
    pose proof REL as (_ & _ & E3 & _ & E5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (SAU_VOP_slots.VOP_format_cellsSAU F K SPE s sv m SPR SLOTS) as (_ & _ & WS).
     
    unfold dsl_vopD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; rewrite EQ, Z.sub_diag; reflexivity).
    set (d1 := sd_n_chk d (d_n_chk d + 1)).
    set (d2 := sd_failed (sd_n_fail d1 (d_n_fail d1 + 1)) true).
    unfold chk_enter, chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    lazymatch goal with |- implMDA _ _ _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st (fun r s' RNG' ms' => r = (tt, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. subst d1. auto. }
    intros [] d' s' RNG' ms' (E1 & -> & -> & ->). injection E1 as E1. subst d'. cbv beta.
    lazymatch goal with |- implMDA _ _ _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d1 st (fun r s' RNG' ms' => r = (tt, d2) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. subst d2. auto. }
    intros [] d' s' RNG' ms' (E2 & -> & -> & ->). injection E2 as E2. subst d'. cbv beta.
     
    apply A_zallocA.implMDA_prefix.
    eapply (VOP_emptySAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c m FR fc);
      [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | rewrite E3, E5; exact EQ | exact V | exact WFC | exact FP6 |].
    eapply (VOP_short_noteSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) SAU_FMT_SHORT c m FR fc);
      [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | unfold ARM_STACK_A in ALS; lia | lia
      | left; unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia | rewrite E18; lia | rewrite E19; lia
      | exact V | exact WFC | exact MEMI | exact WS | exact FP6 | eapply ExecF.rng_sub'; [exact FRNG| lia] |].
    intros m1 V1 MU1 WM1 MI1 _. apply ExecF.evtF_done.
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (VOP_short_vmcSAU c)).
    { clear - REL. subst d2 d1. destruct c; unfold VOP_short_vmcSAU; vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by lia. assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by lia.
      clear - WF C1 C2. subst d2 d1. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 120, V_A F + 140)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia| constructor]. }
    assert (CL : MemInvA librep hp AI F RNG d2 st m1 /\ sprivSAU F SPE s sv m1 /\ presFA AI F (winFSAU F SPE) m m1).
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m1
                s sv c (VOP_short_vmcSAU c) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU1 WM1 MI1);
        [ eapply stk_munchA; [exact STK| exact MU1| exact WM1| cbn; split; [lia| exact I]]
        | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V1 | exact REL2 | exact WF2 | first [reflexivity|destruct c; reflexivity].. | first [exact GZB | exact (proj1 GZB)] ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    pose proof MC2 as MO2. apply MemInvAc_iff in MO2. destruct MO2 as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK2 & _ & _ & SZ02 & SW2 & _).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2 d1; dvcbnA; lia).
    unfold lregs0SAU.
    unfold ImplA.implMDA. eapply SysStepF.implF_epost_evtF.
    { eapply (HVNOTE (run_ctxSAU F) RNG d2 st m1 c2 Printf_fmts.FMT_expect_short _ [] SAU_FMT_SHORT (ac_sp F) []).
      - exact (run_ctx_siteSAU F K SPE SP).
      - exact (fpA_runSAU F K SPE RNG SP FP).
      - exact (minvc_to_runSAU librep hp AI F K SPE s sv RNG d2 st m1 c2 SP SPR1 MC2).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSAU ac_sp]. lia.
      - cbn [run_ctxSAU ac_sp]. unfold zlength. cbn [length]. lia.
      - pose proof (proj2 (spctx_s1SAU F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - exact I.
      - apply Printf_lines.line_expect_short.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
      - lazymatch goal with |- Forall _ ?l => change (KitFacts.bytes_ok l) end.
        repeat first [apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_cons; [lia|]| apply KitFacts.bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    intros [[[] d3] s3] RNG3 ms3. cbn [fst snd].
    intros (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                & EMS & FRM3 & ED3 & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [snd] in ED3, MI3 |- *. subst ms3.
    rewrite (ret_pc_even SAU_V_SHORT_RET ltac:(vm_compute; split; congruence) ltac:(vm_compute; reflexivity)).
    apply (VOP_short_joinSAU RNG3 _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) m3 FR3 fc3
      (wz SAU_V_SHORT_RET) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    split; [exact LE3|]. exists (wz SAU_V_SHORT_RET), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x20, x22, x24,
      t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [| split].
    - eexists.
      eapply (minvc_from_runSAU librep hp AI F K SPE RNG3 d3 s3 m1 m3 _ (ac_sp F) SP ltac:(lia));
        [ exact STK2 | exact SZ02 | exact SW2 | exact MU3 | exact WM3 | exact MI3 ].
    - eapply (sprivSAU_presFA AI F K SPE (winVA F) s sv m1 m3 SP SPR1); [| exact (win_privSAU_winVA F K SPE SP)].
      eapply (presFA_from_runSAU AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3].
    - eapply presFA_trans; [exact PR1|].
      eapply presFA_weaken;
        [eapply (presFA_from_runSAU AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3]|].
      intros a Ha. apply winVA_winFSAU. exact Ha.
  Qed.
End ShortSAU.
