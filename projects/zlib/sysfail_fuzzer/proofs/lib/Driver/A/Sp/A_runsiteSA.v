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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA ASpKitFSA ASpCloseSA ASpKitBSA ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Definition run_ctxSA (F : actxA) : actxA :=
  ACTXA (ac_sp F + 128) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F)
        (ac_sp F + 128 - ARM_STACK_A) (ac_ab F) (ac_L F).

Section RunSiteSA.
  Context {rc : runConstT}.

   
  Lemma run_ctx_siteSA : forall F K SPE, spctx_okSA F K SPE -> actx_siteA (run_ctxSA F).
  Proof.
    intros F K SPE SP.
    destruct (up_ctx_siteSA F K SPE SP)
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    unfold up_ctxSA in B2, B3. cbn [ac_sp ac_lo] in B2, B3.
    unfold actx_siteA.
    refine (conj B1 (conj _ (conj _ (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 (conj B10 (conj B11 (conj B12
              (conj B13 (conj B14 (conj B15 (conj B16 B17))))))))))))))));
      cbn [run_ctxSA ac_sp ac_lo]; lia.
  Qed.

   
  Lemma fpA_runSA : forall F K SPE RNG, spctx_okSA F K SPE -> fpA F RNG -> fpA (run_ctxSA F) RNG.
  Proof.
    intros F K SPE RNG SP (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    pose proof SP as (AOK & _). pose proof AOK as (_ & ALO & ALS & _).
    assert (SH : shadow_of (ac_lo F) <= shadow_of (ac_sp F + 128 - ARM_STACK_A)).
    { rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) 8 ltac:(lia) ltac:(lia)). lia. }
    unfold fpA. cbn [run_ctxSA ac_lo ac_L ac_fr].
    refine (conj _ (conj _ (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 P9)))))))).
    - eapply ExecF.rng_sub'; [exact P1| lia].
    - eapply ExecF.rng_sub'; [exact P2| lia].
  Qed.

   
  Lemma run_ctx_topSA : forall F K SPE, spctx_okSA F K SPE ->
    ac_sp F <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F).
  Proof.
    intros F K SPE SP. pose proof (al_top_speSA F K SPE SP) as T. destruct (spctx_s1SA F K SPE SP) as (C & _). lia.
  Qed.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma minvc_to_runSA : forall F K SPE k s sv RNG d st m c,
    spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> MemInvAc librep hp AI F RNG d st m c ->
    MemInvAc librep hp AI (run_ctxSA F) RNG d st m c.
  Proof.
    intros F K SPE k s sv RNG d st m c SP SPR MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    apply MemInvAc_iff. exists LA, LBL, errv.
    close_ctxSA F K SPE SP.
    destruct SPR as ((X & sh & sn & stw & pad & S1) & (padc & EP & S2) & FK & SZ & SW).
    pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn stw pad) as E1.
    pose proof (stk_of_rw_cells psegsAS m (ac_sp F) _ S1) as SF.
    assert (P0 : 0 <= Z.of_nat (cells_size padc)) by lia.
    unfold SA_TR_FRAME, SA_TR_SAVES in *.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
     
    assert (STK' : stk psegsAS m (ac_sp F + 128 - ARM_STACK_A) (ac_sp F + 128)).
    { apply (stk_merge psegsAS m _ (ac_sp F)).
      - exact (proj2 (stk_split psegsAS m (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) (ac_sp F) STK
                        ltac:(unfold ARM_STACK_A in *; lia))).
      - exact (proj1 (stk_split psegsAS m (ac_sp F) (ac_sp F + 128) _ SF ltac:(lia))).
      - unfold ARM_STACK_A; lia. }
     
    assert (SZ0' : stk_shz0 psegsAS m (ac_sp F + 128) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A1.
      pose proof (shz0_sub psegsAS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ) as A2.
      replace (ac_sp F) with (ac_sp F + 128 - ARM_STACK_A + (ARM_STACK_A - 128)) in A2 at 1 by lia.
      pose proof (shz0_app psegsAS m (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 128 + 128) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SW' : stk_shw psegsAS m (ac_sp F + 128) ARM_STACK_A).
    { unfold stk_shw in *.
      pose proof (shw_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SW0) as A1.
      pose proof (shw_sub psegsAS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SW) as A2.
      replace (ac_sp F) with (ac_sp F + 128 - ARM_STACK_A + (ARM_STACK_A - 128)) in A2 at 1 by lia.
      pose proof (shw_app psegsAS m (ac_sp F + 128 - ARM_STACK_A) (ARM_STACK_A - 128) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 128 + 128) with ARM_STACK_A in A3 by lia. exact A3. }
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj LR (conj AEF (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj STK' (conj AUX (conj RTC (conj SZ0' (conj SW'
             (conj SHZV (conj GLOB (conj VHU (conj PENA (conj ERRV (conj SYSC (conj SBUF GZB))))))))))))))))))))))))))))).
  Qed.

   
  Lemma minvc_from_runSA : forall F K SPE RNG d st m m' c sp,
    spctx_okSA F K SPE -> sp <= ac_sp F ->
    stk psegsAS m (ac_lo F) (ac_sp F) -> stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A ->
    stk_shw psegsAS m (ac_sp F) ARM_STACK_A ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.noteWA (run_ctxSA F) sp) m m' ->
    wmono psegsAS m m' ->
    MemInvAc librep hp AI (run_ctxSA F) RNG d st m' c -> MemInvAc librep hp AI F RNG d st m' c.
  Proof.
    intros F K SPE RNG d st m m' c sp SP SPL STK0 SZ00 SW00 MU WM MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    apply MemInvAc_iff. exists LA, LBL, errv.
    close_ctxSA F K SPE SP.
    pose proof (@ATOP_range rc) as (TA1 & TA2). unfold ATOP_MIN, ATOP_MAX in TA1, TA2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    change (stk psegsAS m' (ac_sp F + 128 - ARM_STACK_A) (ac_sp F + 128)) in STK.
    change (stk_shz0 psegsAS m' (ac_sp F + 128) ARM_STACK_A) in SZ0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.noteWA in MU. cbn [run_ctxSA ac_lo ac_L] in MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKR.
    pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) as FZ.
    pose proof (div8_bounds sp) as D2.
    pose proof (div8_bounds (ac_sp F + 128 - ARM_STACK_A)) as D3.
    pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F))) as D4.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A)) as D5.
    pose proof (div8_bounds (ac_sp F - ARM_STACK_A + 128 - 1)) as D6.
    assert (Q1e : ac_sp F = 32 * (ac_sp F / 32)) by (clear - Q1; pose proof (Z.div_mod (ac_sp F) 32 ltac:(lia)); lia).
     
    assert (STKF : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsAS m' _ (ac_sp F + 128 - ARM_STACK_A)).
      - eapply stk_transport_disjoint;
          [exact (proj1 (stk_split psegsAS m (ac_lo F) (ac_sp F + 128 - ARM_STACK_A) (ac_sp F) STK0
                           ltac:(unfold ARM_STACK_A in *; lia)))
          | exact MU| exact WM|].
        cbn [disjoint_from]. rewrite !shadow_of_div.
        unfold V_A in *. cbn [run_ctxSA ac_fr] in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
        unfold amem_rng, SA_V_OFF, SA_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
      - exact (proj1 (stk_split psegsAS m' _ (ac_sp F) _ STK ltac:(unfold ARM_STACK_A in *; lia))).
      - unfold ARM_STACK_A in *; lia. }
     
    assert (SZF : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A) 128
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ00) as A1.
      assert (A1' : shz0 psegsAS m' (ac_sp F - ARM_STACK_A) 128).
      { eapply shz0_munchA; [exact A1| exact MU|].
        rewrite nshz_val by (unfold ARM_STACK_A in *; lia).
        cbn [disjoint_from]. rewrite !shadow_of_div.
        unfold V_A in *. cbn [run_ctxSA ac_fr] in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
        unfold amem_rng, SA_V_OFF, SA_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia. }
      pose proof (shz0_sub psegsAS m' (ac_sp F + 128 - ARM_STACK_A) ARM_STACK_A (ac_sp F - ARM_STACK_A + 128) (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A2.
      pose proof (shz0_app psegsAS m' (ac_sp F - ARM_STACK_A) 128 (ARM_STACK_A - 128)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(unfold ARM_STACK_A in *; lia) A1' A2) as A3.
      replace (128 + (ARM_STACK_A - 128)) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SWF : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW00| exact WM]. }
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj LR (conj AEF (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj STKF (conj AUX (conj RTC (conj SZF (conj SWF
             (conj SHZV (conj GLOB (conj VHU (conj PENA (conj ERRV (conj SYSC (conj SBUF GZB))))))))))))))))))))))))))))).
  Qed.

   
  Lemma presFA_from_runSA : forall F K SPE m m' sp,
    spctx_okSA F K SPE -> sp <= ac_sp F ->
    presFA AI (run_ctxSA F) (winVA (run_ctxSA F)) m m' ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.noteWA (run_ctxSA F) sp) m m' ->
    wmono psegsAS m m' ->
    (forall a, sp <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F K SPE m m' sp SP SPL PR MU WM KSP.
    close_ctxSA F K SPE SP.
    pose proof (@ATOP_range rc) as (TA1 & TA2). unfold ATOP_MIN, ATOP_MAX in TA1, TA2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.noteWA in MU. cbn [run_ctxSA ac_lo ac_L ac_fr] in MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKR.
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
          pose proof (div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F))) as D4.
          pose proof (div8_bounds OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) as FZ.
          subst a. apply MU. rewrite wa_unsigned by (rewrite shadow_of_div; unfold SHB, ARM_STACK_A in *; lia).
          assert (XH : a' / 8 + SHB < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; lia).
          assert (XL : SHB <= a' / 8 + SHB) by (unfold ARM_STACK_A in *; lia).
          assert (AS : amem_rng (ac_sp F) 128) by (unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia).
          assert (PV : ~ (V_A F + 144 <= shadow_of a' < V_A F + 144 + 24)).
          { eapply (shadow_apart (ac_sp F) 128 (V_A F + 144) 24 a' AS); [| lia].
            unfold amem_rng, SA_V_SIZE in *. lia. }
          cbn [outside].
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
          5: { replace (V_A (run_ctxSA F) + 168) with (V_A F + 144 + 24) by (unfold V_A; cbn [run_ctxSA ac_fr]; lia).
               exact PV. }
          all: rewrite !shadow_of_div.
          all: unfold V_A in *; cbn [ac_fr] in *.
          all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
          all: unfold amem_rng, SA_V_OFF, SA_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *.
          all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
          1: lia.
        * apply PR; [exact Ha|]. right. right. right. right. exists a'.
          split; [left; cbn [run_ctxSA ac_sp]; lia| exact (conj NW E)].
      + apply PR; [exact Ha|]. right. right. right. right. exists a'. split; [right; exact Hf| exact (conj NW E)].
  Qed.
End RunSiteSA.
