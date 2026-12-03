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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

 
Lemma warmA_of_vsSAU : forall F LOW W, win_vs F LOW W -> ac_lo F + 4096 <= LOW -> warmA F W [].
Proof.
  intros F LOW W HW HL. unfold warmA, warmGA. eapply Forall_impl; [| exact HW].
  intros [l h] [X|X]; cbn [fst snd] in X; unfold warm_bodyA, warm_baseA; cbn [fst snd].
  - right. right. left. lia.
  - left. lia.
Qed.



Ltac close_ctxSAU F K SPE SP :=
  destruct (spctx_speSAU F K SPE SP) as (H512 & S16 & S47);
  destruct (spctx_s1SAU F K SPE SP) as (CS & _);
  pose proof SP as (AOK & FK5 & _);
  pose proof AOK as (Q1 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV & VIM
                     & VAB & SMF0 & SMF3 & _);
  pose proof (@ATOP_lo _) as AL; pose proof (@ATOP_hi _) as AH;
  pose proof (FKA _ FK5) as FKF;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF;
  rewrite fk_fsize_trSAU in FKF;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF;
  unfold SAU_TR_FRAME in H512;
  assert (F0 : 0 <= ac_fr F) by lia;
  assert (VLO : V_A F + SAU_V_SIZE <= ac_lo F) by (unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia).

Section CloseSAU.
  Context {rc : runConstT}.

   
  Lemma sprivSAU_munchVS : forall F K SPE s sv m m' W LOW,
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> munch W m m' -> wmono psegsAUS m m' ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    sprivSAU F SPE s sv m'.
  Proof.
    intros F K SPE s sv m m' W LOW SP SPR MU WM HW HL1 HL2.
    close_ctxSAU F K SPE SP.
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    assert (DJ : forall A n, A + n <= ac_lo F -> (A + n <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> disjoint_from W A n).
    { intros A n H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    eapply (sprivSAU_frame F K SPE s sv m m' W SP SPR MU WM).
    - eapply disjoint_from_vs; [exact HW| right; lia| right; lia].
    - apply DJ; [unfold SAU_V_OFF; lia| left; unfold V_A; lia].
    - rewrite fk_fsize_trSAU. apply DJ; [lia| right; unfold V_A; lia].
    - pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
      apply disjoint_from_band; [exact HA| |]; rewrite ?nshz_val, ?shadow_of_div by lia; unfold SHB, HIGHMEM_LO; lia.
    - pose proof (div8_bounds (ac_fr F)).
      apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div;
        (let n := eval vm_compute in (cells_size (shcellsSAU SAU_TR_SH_LEFT)) in change (cells_size (shcellsSAU SAU_TR_SH_LEFT)) with n);
        unfold SHB, HIGHMEM_LO; lia.
    - pose proof (div8_bounds (ac_fr F)).
      apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div;
        (let n := eval vm_compute in (cells_size (shcellsSAU SAU_TR_SH_TAIL)) in change (cells_size (shcellsSAU SAU_TR_SH_TAIL)) with n);
        unfold SAU_TR_SH_TAIL_OFF, SHB, HIGHMEM_LO; lia.
  Qed.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma presFA_munchVS : forall F K SPE RNG st LA LBL m m' W LOW,
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st)
      (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAUS m m' -> win_vs F LOW W -> ac_lo F + 4096 <= LOW ->
    presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG st LA LBL m m' W LOW SP HP MU WM HW HL1.
    pose proof SP as (AOK & _).
    pose proof (warmA_of_vsSAU _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
    intros a Ha. apply winVA_winFSAU. exact Ha.
  Qed.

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

   
  Lemma minv_munchVS : forall F K SPE RNG (d d' : DS) st m m' (c c' : vmc) LA LBL errv W LOW,
    spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m c LA LBL errv ->
    munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI F RNG d' st m' c'.
  Proof.
    intros F K SPE RNG d d' st m m' c c' LA LBL errv W LOW SP MO MU WM MI' ST' HW HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN GZ.
    close_ctxSAU F K SPE SP.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof (warmA_of_vsSAU _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    assert (DJ : forall A n, A + n <= ac_lo F -> (A + n <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> disjoint_from W A n).
    { intros A n H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from W A n).
    { intros A n H1. apply DJ; [unfold SAU_V_SIZE in VLO; lia| left; exact H1]. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' st st m m'
              W [] c c' LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF'
              EAR EHV EA EH ET EB EP EC ES EN _ _ GZ).
    - eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, SAU_V_OFF; lia.
    - unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
    - eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, SAU_V_OFF; lia..|].
      intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (_ & _ & BR).
      apply DJ; lia.
    - rewrite ET. eapply sys_cells_imgSAU; [exact SYSC| exact MU|]. apply DJI. lia.
    - eapply sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia.
  Qed.

  

  Lemma frag_closeSAU : forall F K SPE RNG (d d' : DS) st m m' s sv (c c' : vmc) LA LBL errv W LOW,
    spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m c LA LBL errv -> sprivSAU F SPE s sv m ->
    munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvA librep hp AI F RNG d' st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG d d' st m m' s sv c c' LA LBL errv W LOW SP MO SPR MU WM MI' ST' HW HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN GZ.
    split; [| split].
    - exists c'. exact (minv_munchVS F K SPE RNG d d' st m m' c c' LA LBL errv W LOW SP MO MU WM MI' ST' HW HL1 HL2 V' REL' WF'
                          EAR EHV EA EH ET EB EP EC ES EN GZ).
    - exact (sprivSAU_munchVS F K SPE s sv m m' W LOW SP SPR MU WM HW HL1 HL2).
    - pose proof MO as (_ & _ & _ & _ & _ & HP & _).
      exact (presFA_munchVS F K SPE RNG st LA LBL m m' W LOW SP HP MU WM HW HL1).
  Qed.
End CloseSAU.
