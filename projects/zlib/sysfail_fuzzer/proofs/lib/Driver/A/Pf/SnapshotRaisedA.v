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
  ACTXA (ac_sp F + 416) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F)
        (ac_sp F + 416 - ARM_STACK_A) (ac_ab F) (ac_L F).

Section RunSiteSA.
  Context {rc : runConstT}.

   
  Lemma run_ctx_siteSA : forall F K SPE, spctx_okSA F K SPE -> actx_siteA (run_ctxSA F).
  Proof.
    intros F K SPE SP. close_ctxSA F K SPE SP.
    pose proof (al_top_speSA F K SPE SP) as AT. pose proof SP as (_ & _ & _ & _ & _ & SAB & _). assert (CLOW:ac_sp F+416<=SPE) by (destruct CS;lia).
    destruct (up_ctx_siteSA F K SPE SP) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    unfold up_ctxSA in B2, B3, B4, B8. cbn [ac_sp ac_lo ac_ab ac_L] in B2,B3,B4,B8.
    unfold actx_siteA, run_ctxSA; cbn [ac_sp ac_lo ac_ab ac_L ac_fr ac_fk ac_buf ac_lb].
    refine (conj _ (conj _ (conj _ (conj _ (conj B5 (conj B6 (conj B7 (conj _ (conj B9 (conj B10 (conj B11 (conj B12 (conj B13 (conj B14 (conj B15 (conj B16 B17))))))))))))))));
      first [lia | clear - Q1; Z.div_mod_to_equations;lia | match goal with |- ?g => idtac g end; fail].
  Qed.

   
  Lemma fpA_runSA : forall F K SPE RNG, spctx_okSA F K SPE -> fpA F RNG -> fpA (run_ctxSA F) RNG.
  Proof.
    intros F K SPE RNG SP (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    pose proof SP as (AOK & _). pose proof AOK as (_ & ALO & ALS & _).
    assert (SH : shadow_of (ac_lo F) <= shadow_of (ac_sp F + 416 - ARM_STACK_A)).
    { rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_lo F) (ac_sp F + 416 - ARM_STACK_A) 8 ltac:(lia) ltac:(lia)). lia. }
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
    pose proof (stk_of_rw_cells psegsAS m _ _ S2) as SF2.
    rewrite cells_size_app in SF2.
    pose proof (sa_saves_cells_size (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                  (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)) as SAV.
    unfold SA_TR_FRAME, SA_TR_SAVES in SAV,EP,SF2. rewrite Nat2Z.inj_add in SF2. unfold sv_cellsSA in SF2.
    assert (SS : stk psegsAS m (ac_sp F) SPE).
    { eapply stk_merge; [exact SF| |lia].
      match goal with |- stk _ _ ?a ?b => replace a with (ac_sp F+408) by lia end.
      match type of SF2 with stk _ _ ?a ?b => replace b with SPE in SF2 by lia end. exact SF2. }
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
     
    assert (STK' : stk psegsAS m (ac_sp F + 416 - ARM_STACK_A) (ac_sp F + 416)).
    { apply (stk_merge psegsAS m _ (ac_sp F)).
      - exact (proj2 (stk_split psegsAS m (ac_lo F) (ac_sp F + 416 - ARM_STACK_A) (ac_sp F) STK
                        ltac:(unfold ARM_STACK_A in *; lia))).
      - exact (proj1 (stk_split psegsAS m (ac_sp F) (ac_sp F + 416) _ SS ltac:(lia))).
      - unfold ARM_STACK_A; lia. }
     
    assert (SZ0' : stk_shz0 psegsAS m (ac_sp F + 416) ARM_STACK_A).
    { unfold stk_shz0 in *.
      pose proof (shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 416 - ARM_STACK_A) (ARM_STACK_A - 416)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SZ0) as A1.
      pose proof (shz0_sub psegsAS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 416
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ) as A2.
      replace (ac_sp F) with (ac_sp F + 416 - ARM_STACK_A + (ARM_STACK_A - 416)) in A2 at 1 by lia.
      pose proof (shz0_app psegsAS m (ac_sp F + 416 - ARM_STACK_A) (ARM_STACK_A - 416) 416
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 416 + 416) with ARM_STACK_A in A3 by lia. exact A3. }
    assert (SW' : stk_shw psegsAS m (ac_sp F + 416) ARM_STACK_A).
    { unfold stk_shw in *.
      pose proof (shw_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A (ac_sp F + 416 - ARM_STACK_A) (ARM_STACK_A - 416)
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(unfold ARM_STACK_A in *; lia) SW0) as A1.
      pose proof (shw_sub psegsAS m (ac_sp F) (SPE - ac_sp F) (ac_sp F) 416
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SW) as A2.
      replace (ac_sp F) with (ac_sp F + 416 - ARM_STACK_A + (ARM_STACK_A - 416)) in A2 at 1 by lia.
      pose proof (shw_app psegsAS m (ac_sp F + 416 - ARM_STACK_A) (ARM_STACK_A - 416) 416
                    ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
                    ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(clear - Q1; unfold ARM_STACK_A; Z.div_mod_to_equations; lia)
                    ltac:(lia) A1 A2) as A3.
      replace (ARM_STACK_A - 416 + 416) with ARM_STACK_A in A3 by lia. exact A3. }
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj LR (conj AEF (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj STK' (conj AUX (conj RTC (conj SZ0' (conj SW'
             (conj SHZV (conj GLOB (conj VHU (conj PENA (conj ERRV (conj SYSC (conj SBUF GZB))))))))))))))))))))))))))))).
  Qed.

End RunSiteSA.
