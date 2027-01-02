(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA ShadowKitA BlkFactsKA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdParamsStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateDictionaryCallPreA.
Section DsdPreSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa.
  Lemma call_stack : forall F RNG (d : DS) s m c LA LBL errv (pv : Z) (ds : deflate_state) (bi : ablk3) lo sp
      (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) ->
    ab3_addr bi + 16 <= pv -> pv + 112 <= ab3_addr bi + ab3_size bi ->
    ac_lo F = lo -> sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + 65536 <= sp ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.stk_apartA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_fpA RNG m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA.
  Proof.
    intros F RNG d s m c LA LBL errv pv ds bi lo sp ra fc AOK FP MO INB BLO BHI LO1 SPT SP16 SPD RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA _ _ INB). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA ds) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right. exact (bmapA_InDS _ _ _ _ E). }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_preA. rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK0 ltac:(unfold ARM_STACK_A in *; lia)) as [X _].
        exact (proj2 (stk_split psegsAS m (ac_lo F) lo sp X ltac:(unfold ARM_STACK_A in *; lia))). }
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA, GzStackDepthsSA.DEFL_STACK_SA, ARM_STACK_A in *; lia|].
      split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [unfold ARM_STACK_A in *; lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA, GzStackDepthsSA.DEFL_STACK_SA, ARM_STACK_A in *; lia ..| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.strm_ivlsA.
      rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia). constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsDS. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X).
        lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_fpA. rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub;
              [exact FSTK| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA, GzStackDepthsSA.DEFL_STACK_SA, ARM_STACK_A in *; lia
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdParamsStmtSA.PARAMS_STACK_SA, GzStackDepthsSA.DEFL_STACK_SA, ARM_STACK_A in *; lia]|].
    split.
    - intros P n X1 X2 X3. apply (slc_blkDS AI F RNG (psa_m s) LA LBL m bi HP HbiL P n); [lia| lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (slc_blkDS AI F RNG (psa_m s) LA LBL m blk HP (BLB b blk Hb E) P n X1 X2 X3).
  Qed.
End DsdPreSA.
