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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitBSAU ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module ObjOutgoing96.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Definition run_ctxSAU (F : actxA) : actxA :=
  ACTXA (ac_sp F + 96) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F)
        (ac_sp F + 96 - ARM_STACK_A) (ac_ab F) (ac_L F).

Section RunSiteSAU.
  Context {rc : runConstT}.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Definition run_ctx_siteSAU_stmt : Prop := forall F K SPE, spctx_okSAU F K SPE -> actx_siteA (run_ctxSAU F).

  Definition fpA_runSAU_stmt : Prop := forall F K SPE RNG, spctx_okSAU F K SPE -> fpA F RNG -> fpA (run_ctxSAU F) RNG.

  Definition run_ctx_topSAU_stmt : Prop := forall F K SPE, spctx_okSAU F K SPE ->
    ac_sp F <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F).

  Definition minvc_to_runSAU_stmt : Prop := forall F K SPE s sv RNG d st m c,
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> MemInvAc librep hp AI F RNG d st m c ->
    MemInvAc librep hp AI (run_ctxSAU F) RNG d st m c.

  Definition minvc_from_runSAU_stmt : Prop := forall F K SPE RNG d st m m' c sp,
    spctx_okSAU F K SPE -> sp <= ac_sp F ->
    stk psegsAUS m (ac_lo F) (ac_sp F) -> stk_shz0 psegsAUS m (ac_sp F) ARM_STACK_A ->
    stk_shw psegsAUS m (ac_sp F) ARM_STACK_A ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W (ac_L F) (ac_lo (run_ctxSAU F)) sp (V_A F)) m m' ->
    wmono psegsAUS m m' ->
    MemInvAc librep hp AI (run_ctxSAU F) RNG d st m' c -> MemInvAc librep hp AI F RNG d st m' c.

  Definition presFA_from_runSAU_stmt : Prop := forall F K SPE m m' sp,
    spctx_okSAU F K SPE -> sp <= ac_sp F ->
    presFA AI (run_ctxSAU F) (winVA (run_ctxSAU F)) m m' ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W (ac_L F) (ac_lo (run_ctxSAU F)) sp (V_A F)) m m' ->
    wmono psegsAUS m m' ->
    (forall a, sp <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
    presFA AI F (winVA F) m m'.

  Lemma run_ctx_siteSAU : run_ctx_siteSAU_stmt.
  Proof.
    unfold run_ctx_siteSAU_stmt.
    intros F K SPE SP.
    destruct (up_ctx_siteSAU F K SPE SP)
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    pose proof SP as ((Qbase & Lbase & Sbase & _) & _).
    unfold up_ctxSAU in B2, B3, B4, B8. cbn [ac_sp ac_lo ac_ab ac_L] in B2, B3, B4, B8.
    unfold actx_siteA.
    refine (conj _ (conj _ (conj _ (conj _ (conj B5 (conj B6 (conj B7 (conj _ (conj B9 (conj B10 (conj B11 (conj B12
              (conj B13 (conj B14 (conj B15 (conj B16 B17))))))))))))))));
      cbn [run_ctxSAU ac_sp ac_lo ac_ab ac_L];
      first [lia | clear - Qbase; rewrite Z.add_mod by lia; rewrite Qbase; reflexivity].
  Qed.

  Lemma fpA_runSAU : fpA_runSAU_stmt.
  Proof.
    unfold fpA_runSAU_stmt.
    intros F K SPE RNG SP (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    pose proof SP as (AOK & _). pose proof AOK as (_ & ALO & ALS & _).
    assert (SH : shadow_of (ac_lo F) <= shadow_of (ac_sp F + 96 - ARM_STACK_A)).
    { rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_lo F) (ac_sp F + 96 - ARM_STACK_A) 8 ltac:(lia) ltac:(lia)). lia. }
    unfold fpA. cbn [run_ctxSAU ac_lo ac_L ac_fr].
    refine (conj _ (conj _ (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 P9)))))))).
    - eapply ExecF.rng_sub'; [exact P1| lia].
    - eapply ExecF.rng_sub'; [exact P2| lia].
  Qed.

  Lemma run_ctx_topSAU : run_ctx_topSAU_stmt.
  Proof.
    unfold run_ctx_topSAU_stmt.
    intros F K SPE SP. pose proof (al_top_speSAU F K SPE SP) as T. destruct (spctx_s1SAU F K SPE SP) as (C & _). lia.
  Qed.

  Lemma minvc_to_runSAU : minvc_to_runSAU_stmt.
  Proof.
    unfold minvc_to_runSAU_stmt.
    intros F K SPE s sv RNG d st m c SP SPR MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    apply MemInvAc_iff. exists LA, LBL, errv.
    close_ctxSAU F K SPE SP.
    destruct SPR as (_ & _ & _ & _ & _ & _ & _ & SZ & SF & SW).
    assert (FRAME : ac_sp F + 96 <= SPE) by lia.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & CountCells & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).

    assert (STK' : stk psegsAUS m (ac_sp F + 96 - ARM_STACK_A) (ac_sp F + 96)).
    { apply (stk_merge psegsAUS m _ (ac_sp F)).
      - exact (proj2 (stk_split psegsAUS m (ac_lo F) (ac_sp F + 96 - ARM_STACK_A) (ac_sp F) STK
                        ltac:(unfold ARM_STACK_A in *; lia))).
      - exact (proj1 (stk_split psegsAUS m (ac_sp F) (ac_sp F + 96) _ SF ltac:(lia))).
      - unfold ARM_STACK_A; lia. }

    assert (SZ0' : stk_shz0 psegsAUS m (ac_sp F + 96) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 96 - ARM_STACK_A) (ARM_STACK_A - 96)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A1.
      pose proof (shz0_sub psegsAUS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 96
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ) as A2.
      replace (ac_sp F) with (ac_sp F + 96 - ARM_STACK_A + (ARM_STACK_A - 96)) in A2 at 1 by lia.
      pose proof (shz0_app psegsAUS m (ac_sp F + 96 - ARM_STACK_A) (ARM_STACK_A - 96) 96
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 96 + 96) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SW' : stk_shw psegsAUS m (ac_sp F + 96) ARM_STACK_A).
    { unfold stk_shw in *.
      pose proof (shw_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 96 - ARM_STACK_A) (ARM_STACK_A - 96)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SW0) as A1.
      pose proof (shw_sub psegsAUS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 96
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SW) as A2.
      replace (ac_sp F) with (ac_sp F + 96 - ARM_STACK_A + (ARM_STACK_A - 96)) in A2 at 1 by lia.
      pose proof (shw_app psegsAUS m (ac_sp F + 96 - ARM_STACK_A) (ARM_STACK_A - 96) 96
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 96 + 96) with ARM_STACK_A in A3 by lia. exact A3. }
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj LR (conj CountCells (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj STK' (conj AUX (conj RTC (conj SZ0' (conj SW'
             (conj SHZV (conj GLOB (conj VHU (conj PENA (conj ERRV (conj SYSC (conj SBUF GZB))))))))))))))))))))))))))))).
  Qed.

  Lemma minvc_from_runSAU : minvc_from_runSAU_stmt.
  Proof.
    unfold minvc_from_runSAU_stmt.
    intros F K SPE RNG d st m m' c sp SP SPL STK0 SZ00 SW00 MU WM MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    apply MemInvAc_iff. exists LA, LBL, errv.
    close_ctxSAU F K SPE SP.
    pose proof (@ATOP_range rc) as (TA1 & TA2). unfold ATOP_MIN, ATOP_MAX in TA1, TA2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & CountCells & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    change (stk psegsAUS m' (ac_sp F + 96 - ARM_STACK_A) (ac_sp F + 96)) in STK.
    change (stk_shz0 psegsAUS m' (ac_sp F + 96) ARM_STACK_A) in SZ0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW in MU; cbn [app] in MU. cbn [run_ctxSAU ac_lo ac_L] in MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKR.
    pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) as FZ.
    pose proof (div8_bounds sp) as D2.
    pose proof (div8_bounds (ac_sp F + 96 - ARM_STACK_A)) as D3.
    pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))) as D4.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A)) as D5.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A + 96 - 1)) as D6.
    assert (Q1e : ac_sp F = 32 * (ac_sp F / 32)) by (clear - Q1; pose proof (Z.div_mod (ac_sp F) 32 ltac:(lia)); lia).

    assert (STKF : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsAUS m' _ (ac_sp F + 96 - ARM_STACK_A)).
      - eapply stk_transport_disjoint;
          [exact (proj1 (stk_split psegsAUS m (ac_lo F) (ac_sp F + 96 - ARM_STACK_A) (ac_sp F) STK0
                           ltac:(unfold ARM_STACK_A in *; lia)))
          | exact MU| exact WM|].
        cbn [disjoint_from]. rewrite !shadow_of_div.
        unfold V_A in *. cbn [run_ctxSAU ac_fr] in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        unfold amem_rng, SAU_V_OFF, SAU_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
      - exact (proj1 (stk_split psegsAUS m' _ (ac_sp F) _ STK ltac:(unfold ARM_STACK_A in *; lia))).
      - unfold ARM_STACK_A in *; lia. }

    assert (SZF : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A) 96
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ00) as A1.
      assert (A1' : shz0 psegsAUS m' (ac_sp F - ARM_STACK_A) 96).
      { eapply shz0_munchA; [exact A1| exact MU|].
        rewrite nshz_val by (unfold ARM_STACK_A in *; lia).
        cbn [disjoint_from]. rewrite !shadow_of_div.
        unfold V_A in *. cbn [run_ctxSAU ac_fr] in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        unfold amem_rng, SAU_V_OFF, SAU_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia. }
      pose proof (shz0_sub psegsAUS m' (ac_sp F + 96 - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A + 96) (ARM_STACK_A - 96)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A2.
      pose proof (shz0_app psegsAUS m' (ac_sp F - ARM_STACK_A) 96 (ARM_STACK_A - 96)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) A1' A2) as A3.
      replace (96 + (ARM_STACK_A - 96)) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SWF : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW00| exact WM]. }
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj LR (conj CountCells (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj STKF (conj AUX (conj RTC (conj SZF (conj SWF
             (conj SHZV (conj GLOB (conj VHU (conj PENA (conj ERRV (conj SYSC (conj SBUF GZB))))))))))))))))))))))))))))).
  Qed.

  Lemma presFA_from_runSAU : presFA_from_runSAU_stmt.
  Proof.
    unfold presFA_from_runSAU_stmt.
    intros F K SPE m m' sp SP SPL PR MU WM KSP.
    close_ctxSAU F K SPE SP.
    pose proof (@ATOP_range rc) as (TA1 & TA2). unfold ATOP_MIN, ATOP_MAX in TA1, TA2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW in MU; cbn [app] in MU. cbn [run_ctxSAU ac_lo ac_L ac_fr] in MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKR.
    intros a Ha HC.
    destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
    - split; [apply KSP; lia| intros X; apply WM; exact X].
    - apply PR; [exact Ha|]. right. left. exact H.
    - apply PR; [exact Ha|]. right. right. left. exists b. exact (conj Hb (conj Hr NW)).
    - apply PR; [exact Ha|]. right. right. right. left. exact H.
    - destruct Ha' as [Hs|Hf].
      + destruct (Z_lt_le_dec a' (ac_sp F + 96)) as [LT|GE].
        *
          split; [| intros X; apply WM; exact X].
          pose proof (div8_bounds a') as D1. pose proof (div8_bounds sp) as D2.
          pose proof (div8_bounds (ac_sp F + 96 - ARM_STACK_A)) as D3.
          pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))) as D4.
          pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) as FZ.
          subst a. apply MU. rewrite wa_unsigned by (rewrite shadow_of_div; unfold SHB, ARM_STACK_A in *; lia).
          assert (XH : a' / 8 + SHB < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; lia).
          assert (XL : SHB <= a' / 8 + SHB) by (unfold ARM_STACK_A in *; lia).
          assert (AS : amem_rng (ac_sp F) 96) by (unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia).
          assert (PV : ~ (V_A F + 144 <= shadow_of a' < V_A F + 144 + 24)).
          { eapply (shadow_apart (ac_sp F) 96 (V_A F + 144) 24 a' AS); [| lia].
            unfold amem_rng, SAU_V_SIZE in *. lia. }
          cbn [outside].
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
          5: { replace (V_A F + 168) with (V_A F + 144 + 24) by lia.
               exact PV. }
          all: rewrite !shadow_of_div.
          all: unfold V_A in *; cbn [ac_fr] in *.
          all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
          all: unfold amem_rng, SAU_V_OFF, SAU_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
          all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
        * apply PR; [exact Ha|]. right. right. right. right. exists a'.
          split; [left; cbn [run_ctxSAU ac_sp]; lia| exact (conj NW E)].
      + apply PR; [exact Ha|]. right. right. right. right. exists a'. split; [right; exact Hf| exact (conj NW E)].
  Qed.

End RunSiteSAU.

End ObjOutgoing96.
From Stdlib Require Import ZArith NArith List Strings.String Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
Import -(notations) DslBytes DslState DState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Unset Lia Cache.

Local Lemma v_obj_check_evalSAU {rc : RunConst.runConstT} :
  forall resv step killdef killinf killgz zdef zinf zgz zfd d st,
  let tgt := DslZlibDSA.zlib_targetSA resv step killdef killinf killgz zdef zinf zgz zfd in
  let L := DslRunD.dtD_limits tgt in
  let report := fun (dn : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
                    (line : list Z) (ok : bool) =>
    DslMonad.bindD (DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa L line)
      (fun _ => DslMonad.retD ok) dn st in
  DslRunD.vop_checkD ModelA.psa_so ModelA.set_so_psa tgt 6 d st =
  if (d_fe d - d_pc d <? 14) then report d (s "expect obj short FAIL"%string ++ [10]) false
  else let '(slot,d1) := A_vop_libA.u8DSA d in
       let '(kind,d2) := A_vop_libA.u8DSA d1 in
       let '(want_n,d3) := A_vop_libA.u32DSA d2 in
       let '(want_h,d4) := A_vop_libA.u64DSA d3 in
       let prefix := s "expect obj slot="%string ++ udecZ slot in
       if Z.of_N (DSL_HANDLES L) <=? slot then report d4 (prefix ++ s " range FAIL"%string ++ [10]) false
       else let e := nthN (Z.to_N slot) (d_h d4) h_empty in
         if h_kind e =? 0 then report d4 (prefix ++ s " dead FAIL"%string ++ [10]) false
         else if negb (DslRunD.kind_matches_u (h_kind e) kind) then
           report d4 (prefix ++ s " want kind="%string ++ udecZ kind ++ s " got kind="%string ++ sdecZ (h_kind e) ++ s " FAIL"%string ++ [10]) false
         else match A_vop_libA.ser_valSA zdef zinf zgz zfd d4 (h_p e) (h_n e) with
         | None => report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " unsupported FAIL"%string ++ [10]) false
         | Some stream =>
           let sr := ser_close L stream in
           let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr))%bool in
           report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " want="%string ++ udecZ want_n ++ s "/"%string ++ hex16 want_h ++ s " got="%string ++ udecN (sr_n sr) ++ s "/"%string ++ hex16 (sr_h sr) ++ (if sr_trunc sr then s " trunc"%string else []) ++ s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok
         end.
Proof.
  intros resv step killdef killinf killgz zdef zinf zgz zfd d st tgt L report.
  assert (BE : forall (A B : Type)
    (r : DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj A)
    (k : A -> DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj B)
    dn sn x, r dn sn = Monad.mret x sn -> DslMonad.bindD r k dn sn = k (fst x) (snd x) sn).
  { intros A B r k dn sn x E. unfold DslMonad.bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. }
  assert (SER : forall k p n dn sn, DslRunD.dtD_serialize tgt k p n dn sn =
    Monad.mret (A_vop_libA.ser_valSA zdef zinf zgz zfd dn p n, dn) sn).
  { intros k p n dn sn. unfold tgt. cbn [DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslRunD.dtD_serialize].
    unfold DslZlibDS.z_serS, A_vop_libA.ser_valSA.
    destruct p as [[bs|bs|z ds|z ist|g|fd]|]; try reflexivity;
      unfold DslPrimD.tget; rewrite A_vop_libA.bindD_pure_evalSA; reflexivity. }
  unfold DslRunD.vop_checkD, DslPrimD.fr_avail. rewrite A_vop_libA.bindD_pure_evalSA.
  cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST
    DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT DslRun.DSL_VOP_OBJ Z.eqb Pos.eqb].
  fold L. unfold report.
  destruct (d_fe d - d_pc d <? 14) eqn:S.
  - assert (E : (14 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; apply Z.ltb_lt in S; lia).
    rewrite E. reflexivity.
  - assert (E : (14 <=? Z.to_N (d_fe d - d_pc d))%N = true) by (apply N.leb_le; apply Z.ltb_ge in S; lia).
    rewrite E. cbv beta iota zeta delta [negb].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u8_evalSA d st)).
    destruct (A_vop_libA.u8DSA d) as [slot d1]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u8_evalSA d1 st)).
    destruct (A_vop_libA.u8DSA d1) as [kind d2]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u32_evalSA d2 st)).
    destruct (A_vop_libA.u32DSA d2) as [wn d3]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u64_evalSA d3 st)).
    destruct (A_vop_libA.u64DSA d3) as [wh dn]. cbv beta iota zeta delta [fst snd].
    destruct (Z.of_N (DSL_HANDLES L) <=? slot); [repeat rewrite <- app_assoc; reflexivity|].
    unfold DslPrimD.handle_at. rewrite A_vop_libA.bindD_pure_evalSA. cbv beta iota zeta delta [fst snd].
    set (e := nthN (Z.to_N slot) (d_h dn) h_empty).
    fold (Z.eqb (h_kind e) 0). destruct (h_kind e =? 0); [repeat rewrite <- app_assoc; reflexivity|].
    destruct (DslRunD.kind_matches_u (h_kind e) kind); cbn [negb]; [|repeat rewrite <- app_assoc; reflexivity].
    rewrite (BE _ _ _ _ _ _ _ (SER (h_kind e) (h_p e) (h_n e) dn st)).
    cbv beta iota zeta delta [fst snd]. destruct (A_vop_libA.ser_valSA zdef zinf zgz zfd dn (h_p e) (h_n e));
      repeat rewrite <- app_assoc; reflexivity.
Qed.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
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

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u32_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require FpKitA.
Section ObjShort.
Context {rc : runConstT}.
Import MState USpTac FpKitA.
Local Open Scope Z_scope.

Local Lemma obj_short_entrySAU : forall (F : actxA) (K : spconstSAU) (SPE : Z)
  (RNG : ExecF.footprint) (c : vmc) (payload : list byte) (m : word -> option byte)
  (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> vop_ctxSAU F RNG c payload m ->
  0 <= mv_pc c -> mv_frame_end c - mv_pc c < 14 ->
  ExecF.evtF psegsAUS RNG
    (fun ms => exists y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
      ms = MS (lregsSAU F SPE y1 y5 y6 y7 y10 (wz AddrAUS.d___str__21)
               y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
              FR (wz SAU_K_NOTE_FAIL) fc None m (seg_rom psegsAUS))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
         x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        FR (wz SAU_V_OBJ) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SP FP CTX PC0 SHORT.
  destruct CTX as (VI & VB & AL & VC & WF & MI & RV & RO & LEN & CUR & FE & REST).
  pose proof (wf_pc _ WF) as R1. pose proof (wf_frame_end _ WF) as R2.
  unfold zu64 in R1, R2. unfold VSIZE in *.
  unfold lregsSAU, SAU_V_OBJ, SAU_K_NOTE_FAIL, SAU_VOP_TABLE.
  remember (V_A F) as V in *. vat_open VC.

  do 12 first
    [ lazymatch goal with
      | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
          unify pc (wz SAU_K_NOTE_FAIL);
          apply ExecF.evtF_done; do 18 eexists; reflexivity
      end
    | brF_f B | brF_t B | zstep ].
Qed.

End ObjShort.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
Section ObjShortClose.
  Context {rc : runConstT}.
Local Definition obj_outregsSAU (F : actxA) (SPE : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (ac_sp F-16)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (V_A F + 192)) (wz 16) x20 (wz SHB) x22 (wz (shadow_of (ac_fr F))) x24
      (wz (V_A F)) (wz 1) (wz (V_A F + 576)) x28 x29 x30 x31.
Local Definition obj_outbackSAU F SPE (ok : bool) (ra x20 x22 x24 : word) : Prop :=
  forall (R' : ExecF.footprint) (fr : bvmap 5 word) (fc : bv 32) (m : mem)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ExecF.evtF psegsAUS R'
      (fun ms => exists j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31,
        ms = MS (lregsSAU F SPE j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31)
                fr (wz (if ok then SAU_JOIN else SAU_FAIL_TAIL)) fc None m (seg_rom psegsAUS))
      (MS (obj_outregsSAU F SPE ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6)
          fr (ret_pc ra) fc None m (seg_rom psegsAUS)).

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

Local Lemma obj_success_line_check : forall slot kind want_n want_h (n : N) h (trunc ok : bool),
  0 <= slot < 2^32 -> 0 <= kind < 2^32 -> 0 <= want_n < 2^64 -> 0 <= want_h < 2^64 ->
  Z.of_N n < 2^64 -> 0 <= h < 2^64 ->
  let sfx := if trunc then DslBytes.s " trunc"%string else [] in
  let line := (DslBytes.s "expect obj slot="%string ++ udecZ slot) ++ DslBytes.s " kind="%string ++ udecZ kind ++
     DslBytes.s " want="%string ++ udecZ want_n ++ DslBytes.s "/"%string ++ hex16 want_h ++
     DslBytes.s " got="%string ++ udecN n ++ DslBytes.s "/"%string ++ hex16 h ++ sfx ++ DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10] in
  PLNm.renders PFm.FMT_expect_obj [PLm.PA_u slot;PLm.PA_u kind;PLm.PA_lu want_n;PLm.PA_lu want_h;
     PLm.PA_lu (Z.of_N n);PLm.PA_lu h;PLm.PA_s sfx;PLm.PA_s (DslRunD.pass_fail ok)] line /\
  1 <= zlength line <= 239 /\ KFm.bytes_ok line.
Proof.
  intros slot kind want_n want_h n h trunc ok SL KD WN WH GN GH sfx line.
  assert (LS : zlength sfx <= 16) by (subst sfx; destruct trunc; cbv; discriminate).
  assert (BS : KFm.bytes_ok sfx) by (subst sfx; destruct trunc; [apply KFm.bytes_ok_s|apply KFm.bytes_ok_nil]).
  split. { unfold line, DslRunD.pass_fail. apply PLNm.line_expect_obj; assumption. }
  assert (UL : forall v, (length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
      destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  assert (HL : forall z, List.length (hex16 z) = 16%nat).
  { assert (HA : forall k v acc, List.length (DslBytes.hex_aux k v acc) = (k+List.length acc)%nat).
    { induction k as [|k IH]; intros v acc; cbn [DslBytes.hex_aux]; [reflexivity|]. rewrite IH. cbn [List.length]. lia. }
    intro z. unfold hex16; rewrite HA; reflexivity. }
  assert (LPF : List.length (DslRunD.pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
  split.
  - pose proof (UL slot). pose proof (UL kind). pose proof (UL want_n). pose proof (UL (Z.of_N n)).
    unfold line,zlength,DslBytes.udecN. rewrite !length_app, !HL, LPF. cbn [List.length DslBytes.s]. unfold zlength in LS. lia.
  - unfold line,DslRunD.pass_fail. destruct ok; repeat first [apply KFm.bytes_ok_app|apply KFm.bytes_ok_s|
      apply KFm.bytes_ok_udecZ|apply KFm.bytes_ok_udecN|apply KFm.bytes_ok_hex16|exact BS|
      apply KFm.bytes_ok_cons; [lia|]|apply KFm.bytes_ok_nil].
Qed.
Local Lemma obj_success_subnote8SAU : forall F K SPE RNG (s0 : trslotsSAU) (sv : svregsSAU) (m0 m : mem)
  (d : DS) (st : PStateA) (c : vmc) (slot kind want_n want_h : Z) (n : N) (h : Z) (trunc ok : bool)
  (ra x5 x6 x7 x20 x22 x24 x28 x29 x30 x31 : word) (fr : bvmap 5 word) (fc : bv 32),
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s0 sv m -> presFA AI F (winFSAU F SPE) m0 m -> dconstSAU K d ->
  frm0 fc -> d_out_bytes d + 239 < 2^63 -> d_n_fail d + 2 < 2^63 ->
  0 <= slot < 2^32 -> 0 <= kind < 2^32 -> 0 <= want_n < 2^64 -> 0 <= want_h < 2^64 ->
  Z.of_N n < 2^64 -> 0 <= h < 2^64 ->
  let A := AddrAUS.d___str__26 in
  let sfxw := wz (if trunc then AddrAUS.d___str__27 else AddrAUS.d___str__28) in
  let pfw := wz (if ok then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8) in
  bytes_at psegsAUS m (ac_sp F-16) (u64s [sfxw;pfw]) ->
  let sfx := if trunc then DslBytes.s " trunc"%string else [] in
  obj_outbackSAU F SPE ok ra x20 x22 x24 ->
  let line := (DslBytes.s "expect obj slot="%string ++ udecZ slot) ++ DslBytes.s " kind="%string ++ udecZ kind ++
     DslBytes.s " want="%string ++ udecZ want_n ++ DslBytes.s "/"%string ++ hex16 want_h ++
     DslBytes.s " got="%string ++ udecN n ++ DslBytes.s "/"%string ++ hex16 h ++ sfx ++ DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10] in
  ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
     (fun r st' R' ms' => dconstSAU K (snd r) /\ SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s0 sv m0 (ok,snd r) st' R' ms')
     (MS (obj_outregsSAU F SPE ra x5 x6 x7 (wz (V_A F)) (wz A) (wz slot) (wz kind) (wz want_n) (wz want_h) (wz (Z.of_N n)) (wz h) x20 x22 x24 x28 x29 x30 x31)
         fr (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG s0 sv m0 m d st c slot kind want_n want_h n h trunc ok ra x5 x6 x7 x20 x22 x24 x28 x29 x30 x31 fr fc.
  intros SP FP MC SPR PRE DC FRM ROOM FAILROOM SL KD WN WH GN GH A sfxw pfw STW sfx BACK line.
  assert (FF : SAU_VNoteSite.vnote_fmtSAU A PFm.FMT_expect_obj = true) by (vm_compute; reflexivity).
  assert (ASFX : SAU_VNoteSite.vnote_argSAU sfxw (PLm.PA_s sfx)) by
    (unfold sfxw,sfx; destruct trunc; vm_compute; reflexivity).
  assert (APF : SAU_VNoteSite.vnote_argSAU pfw (PLm.PA_s (DslRunD.pass_fail ok))) by
    (unfold pfw; destruct ok; vm_compute; reflexivity).
  set (args := [PLm.PA_u slot;PLm.PA_u kind;PLm.PA_lu want_n;PLm.PA_lu want_h;PLm.PA_lu (Z.of_N n);PLm.PA_lu h;PLm.PA_s sfx;PLm.PA_s (DslRunD.pass_fail ok)]).
  destruct (obj_success_line_check slot kind want_n want_h n h trunc ok SL KD WN WH GN GH) as (REND & LEN & CH).
  fold sfx line args in REND, LEN, CH.
  assert (NOFP : PLm.fp_calls (length PFm.FMT_expect_obj) PFm.FMT_expect_obj args = []) by (vm_compute; reflexivity).
  assert (AA : SAU_VNoteSite.vnote_argsSAU ([wz slot;wz kind;wz want_n;wz want_h;wz (Z.of_N n);wz h] ++ [sfxw;pfw]) args).
  { unfold args. cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
    split; [split; [exact SL|rewrite unsigned_lit by lia;apply Z.mod_small;lia]|].
    split; [split; [exact KD|rewrite unsigned_lit by lia;apply Z.mod_small;lia]|].
    split; [split; [exact WN|apply unsigned_lit;lia]|]. split; [split; [exact WH|apply unsigned_lit;lia]|].
    split; [split; [lia|apply unsigned_lit;lia]|]. split; [split; [exact GH|apply unsigned_lit;lia]|].
    exact (conj ASFX (conj APF I)). }
  close_ctxSAU F K SPE SP.
  pose proof MC as Parts. apply MemInvAc_iff in Parts. destruct Parts as (la & lbl & err & Parts).
  pose proof Parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & SW & _).
  unfold ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (HVNOTE (ObjOutgoing96.run_ctxSAU F) RNG d st m c PFm.FMT_expect_obj line args A (ac_sp F-16) [sfxw;pfw]);
      try exact (ObjOutgoing96.run_ctx_siteSAU F K SPE SP); try exact (ObjOutgoing96.fpA_runSAU F K SPE RNG SP FP);
      try exact (ObjOutgoing96.minvc_to_runSAU librep hp AI F K SPE s0 sv RNG d st m c SP SPR MC);
      try assumption.
    + destruct SMF3 as (p & q & H & _ & _ & Hn & _). exists p; auto.
    + cbn [ObjOutgoing96.run_ctxSAU ac_sp]; lia.
    + cbn [ObjOutgoing96.run_ctxSAU ac_sp]. unfold zlength; cbn [length]; lia.
    + pose proof (proj2 (spctx_s1SAU F K SPE SP)) as NoteSPAlign. clear - NoteSPAlign. Z.div_mod_to_equations; lia.
  - intros [[[] d'] st'] R' ms' POST. cbn [fst snd] in POST |- *.
    destruct POST as (KEEPF & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & FCTL & ED & MI' & PR' & MU & WM & FIX).
    cbn [snd] in ED, MI'.
    pose proof (ObjOutgoing96.minvc_from_runSAU librep hp AI F K SPE R' d' st' m m' _ (ac_sp F-16) SP ltac:(lia) ST SZ SW MU WM MI') as MC'.
    pose proof (ObjOutgoing96.presFA_from_runSAU AI F K SPE m m' (ac_sp F-16) SP ltac:(lia) PR' MU WM FIX) as FRAME.
    pose proof (sprivSAU_presFA AI F K SPE (winVA F) s0 sv m m' SP SPR FRAME (win_privSAU_winVA F K SPE SP)) as PRIVATE.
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
End ObjShortClose.
