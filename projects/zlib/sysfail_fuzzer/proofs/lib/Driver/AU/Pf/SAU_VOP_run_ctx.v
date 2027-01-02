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

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Definition run_ctxSAU (F : actxA) : actxA :=
  ACTXA (ac_sp F + 128) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F)
        (ac_sp F + 128 - ARM_STACK_A) (ac_ab F) (ac_L F).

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
    unfold up_ctxSAU in B2, B3. cbn [ac_sp ac_lo] in B2, B3.
    unfold actx_siteA.
    refine (conj B1 (conj _ (conj _ (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 (conj B10 (conj B11 (conj B12
              (conj B13 (conj B14 (conj B15 (conj B16 B17))))))))))))))));
      cbn [run_ctxSAU ac_sp ac_lo]; lia.
  Qed.

  Lemma fpA_runSAU : fpA_runSAU_stmt.
  Proof.
    unfold fpA_runSAU_stmt.
    intros F K SPE RNG SP (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    pose proof SP as (AOK & _). pose proof AOK as (_ & ALO & ALS & _).
    assert (SH : shadow_of (ac_lo F) <= shadow_of (ac_sp F + 128 - ARM_STACK_A)).
    { rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) 8 ltac:(lia) ltac:(lia)). lia. }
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
    assert (FRAME : ac_sp F + 128 <= SPE) by lia.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & CountCells & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
     
    assert (STK' : stk psegsAUS m (ac_sp F + 128 - ARM_STACK_A) (ac_sp F + 128)).
    { apply (stk_merge psegsAUS m _ (ac_sp F)).
      - exact (proj2 (stk_split psegsAUS m (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) (ac_sp F) STK
                        ltac:(unfold ARM_STACK_A in *; lia))).
      - exact (proj1 (stk_split psegsAUS m (ac_sp F) (ac_sp F + 128) _ SF ltac:(lia))).
      - unfold ARM_STACK_A; lia. }
     
    assert (SZ0' : stk_shz0 psegsAUS m (ac_sp F + 128) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A1.
      pose proof (shz0_sub psegsAUS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ) as A2.
      replace (ac_sp F) with (ac_sp F + 128 - ARM_STACK_A + (ARM_STACK_A - 128)) in A2 at 1 by lia.
      pose proof (shz0_app psegsAUS m (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 128 + 128) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SW' : stk_shw psegsAUS m (ac_sp F + 128) ARM_STACK_A).
    { unfold stk_shw in *.
      pose proof (shw_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SW0) as A1.
      pose proof (shw_sub psegsAUS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SW) as A2.
      replace (ac_sp F) with (ac_sp F + 128 - ARM_STACK_A + (ARM_STACK_A - 128)) in A2 at 1 by lia.
      pose proof (shw_app psegsAUS m (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 128 + 128) with ARM_STACK_A in A3 by lia. exact A3. }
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
    change (stk psegsAUS m' (ac_sp F + 128 - ARM_STACK_A) (ac_sp F + 128)) in STK.
    change (stk_shz0 psegsAUS m' (ac_sp F + 128) ARM_STACK_A) in SZ0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW in MU; cbn [app] in MU. cbn [run_ctxSAU ac_lo ac_L] in MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKR.
    pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) as FZ.
    pose proof (div8_bounds sp) as D2.
    pose proof (div8_bounds (ac_sp F + 128 - ARM_STACK_A)) as D3.
    pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))) as D4.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A)) as D5.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A + 128 - 1)) as D6.
    assert (Q1e : ac_sp F = 32 * (ac_sp F / 32)) by (clear - Q1; pose proof (Z.div_mod (ac_sp F) 32 ltac:(lia)); lia).
     
    assert (STKF : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsAUS m' _ (ac_sp F + 128 - ARM_STACK_A)).
      - eapply stk_transport_disjoint;
          [exact (proj1 (stk_split psegsAUS m (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) (ac_sp F) STK0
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
      pose proof (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ00) as A1.
      assert (A1' : shz0 psegsAUS m' (ac_sp F - ARM_STACK_A) 128).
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
      pose proof (shz0_sub psegsAUS m' (ac_sp F + 128 - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A + 128) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A2.
      pose proof (shz0_app psegsAUS m' (ac_sp F - ARM_STACK_A) 128 (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) A1' A2) as A3.
      replace (128 + (ARM_STACK_A - 128)) with ARM_STACK_A in A3 by lia. exact A3. }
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
      + destruct (Z_lt_le_dec a' (ac_sp F + 128)) as [LT|GE].
        *  
          split; [| intros X; apply WM; exact X].
          pose proof (div8_bounds a') as D1. pose proof (div8_bounds sp) as D2.
          pose proof (div8_bounds (ac_sp F + 128 - ARM_STACK_A)) as D3.
          pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))) as D4.
          pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) as FZ.
          subst a. apply MU. rewrite wa_unsigned by (rewrite shadow_of_div; unfold SHB, ARM_STACK_A in *; lia).
          assert (XH : a' / 8 + SHB < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; lia).
          assert (XL : SHB <= a' / 8 + SHB) by (unfold ARM_STACK_A in *; lia).
          assert (AS : amem_rng (ac_sp F) 128) by (unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia).
          assert (PV : ~ (V_A F + 144 <= shadow_of a' < V_A F + 144 + 24)).
          { eapply (shadow_apart (ac_sp F) 128 (V_A F + 144) 24 a' AS); [| lia].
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
