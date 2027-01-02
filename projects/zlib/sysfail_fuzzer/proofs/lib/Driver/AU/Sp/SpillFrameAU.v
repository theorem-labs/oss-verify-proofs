(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU A_minvA ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_s0win ASpCloseSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AFk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.

 
Tactic Notation "showsk" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
Lemma dframeA_respillSA : forall (F : actxA) (FB : Z) (lo lo' mid : list byte) (sv : list word) W (m m' : mem),
  dframeA F FB lo mid sv m -> munch W m m' ->
  disjoint_from W (ac_s1 F + 96) (Z.of_nat (cells_size (C8 (wz FB) :: CB 16 mid :: map C8 sv))) ->
  rw_cells psegsAUS m' (ac_s1 F) [CB 96 lo'] ->
  dframeA F FB lo' mid sv m'.
Proof.
  intros F FB lo lo' mid sv W m m' D MU DJ N. unfold dframeA in *.
  change (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 96 lo] ++ (C8 (wz FB) :: CB 16 mid :: map C8 sv)) in D.
  apply (proj1 (ABytes.rw_cells_app psegsAUS m (ac_s1 F) _ _)) in D. destruct D as (_ & D1).
  change (Z.of_nat (cells_size [CB 96 lo])) with 96 in D1.
  change (CB 96 lo' :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 96 lo'] ++ (C8 (wz FB) :: CB 16 mid :: map C8 sv)).
  apply (proj2 (ABytes.rw_cells_app psegsAUS m' (ac_s1 F) _ _)). split; [exact N|].
  change (Z.of_nat (cells_size [CB 96 lo'])) with 96.
  eapply rw_cells_munchD; [exact D1| exact MU| exact DJ].
Qed.

Section ArmSpillKitSA.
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

   
  Lemma arm_close_warmSA : forall (F : actxA) RNG (d d' : DS) s (m m' : mem) (c c' : vmc) LA LBL errv W LOW,
    actx_siteA F -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvAo librep hp AI F RNG d' s m' c' LA LBL errv /\ presFA AI F (winVA F) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d d' s m m' c c' LA LBL errv W LOW AOK MO MU WM MI' HW HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1
                       & RV & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [AB.ab_addr AB.ab_size] in FKF.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in FKF.
    assert (F0 : 0 <= ac_fr F) by lia.
    assert (VLO : V_A F + SAU_V_SIZE <= ac_lo F) by (unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof (ASpCloseSAU.warmA_of_vsSAU _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W)
      by (eapply win_vs_amem; [exact HW| exact RV| first [unfold HIGHMEM_LO; lia | showsk "HMLO"]| lia]).
    assert (DJ : forall A n, A + n <= ac_lo F -> (A + n <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> disjoint_from W A n).
    { intros A n H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from W A n).
    { intros A n H1. apply DJ; [unfold SAU_V_SIZE in VLO; lia| left; exact H1]. }
    assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { eapply SAU_s0win.stk_wmono_hiS; [exact STK| exact WM|].
      first [ (clear - AL ALO; lia) | lia | showsk "STKHI" ]. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i g Hi Hg. rewrite EST. rewrite EH in Hg. exact (GZB i g Hi Hg). }
    split.
    - refine (minvo_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' s s m m'
                W [] c c' LA LBL errv MO AOK MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF'
                EAR EHV EA EH ET EB EP EC ES EN _ _ GZ').
      + first [ (eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, SAU_V_OFF; lia)
              | showsk "CLSO" ].
      + first [ (unfold stk_shz0 in *; eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia)
              | showsk "CLSZ" ].
      + eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, SAU_V_OFF; lia..|].
        intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL) as VB.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL) as (_ & _ & BR).
        first [ (apply DJ; lia) | showsk "CLSCR" ].
      + rewrite ET. eapply sys_cells_imgSAU; [exact SYSC| exact MU|]. apply DJI. lia.
      + eapply sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia.
    - exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA SI).
  Qed.

   
  Lemma dfkA_presSA : forall (F : actxA) (FB : Z) (m m' : mem),
    (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB) -> 0 <= FB ->
    dfkA FB m -> presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m'.
  Proof.
    intros F FB m m' FBV F0 (H1 & (bs & H2) & H3) P.
    assert (SZ : AFk.fk_fsize SAU_DS_FKC = 1024) by (vm_compute; reflexivity).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (EV : V_A (arm_ctxA F FB) = V_A F) by reflexivity.
     
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right. right. left. exists (ds_fkblkA FB).
      split; [exact INB|]. unfold ds_fkblkA. cbn [AB.ab_addr AB.ab_size]. rewrite SZ.
      split; [lia|]. unfold winVA. rewrite EV. unfold SAU_V_SIZE in *. lia. }
    unfold dfkA. split; [| split].
    - eapply rw_cells_presFA; [exact P| exact H1|]. cbn [cells_size csize Nat.add].
      intros a Ha. apply CL. lia.
    - exists bs. eapply rw_cells_presFA; [exact P| exact H2|].
      cbn [cells_size csize Nat.add]. unfold SAU_DS_LOC, SAU_DS_LOCSZ.
      intros a Ha. apply CL. lia.
    - eapply rw_cells_presFA; [exact P| exact H3|].
      assert (NS : Z.of_nat (cells_size sau_ds_shcells) <= 127) by (vm_compute; discriminate).
      intros a Ha. rewrite shadow_of_div in Ha. pose proof (div8_bounds FB) as DB.
      unfold aclientA. right. right. right. right.
      destruct (Z.eqb_spec a (FB / 8 + SHB)) as [E|NE].
      + exists FB. rewrite shadow_of_div.
        split; [right; exists (ds_fkblkA FB); split; [exact INB|]; unfold ds_fkblkA; cbn [AB.ab_addr AB.ab_size];
                rewrite SZ; lia|].
        split; [unfold winVA; rewrite EV; unfold SAU_V_SIZE in *; lia| lia].
      + exists (8 * (a - SHB)). rewrite shadow_of_div.
        assert (A8 : 8 * (a - SHB) / 8 = a - SHB) by (rewrite Z.mul_comm; apply Z.div_mul; lia).
        split; [right; exists (ds_fkblkA FB); split; [exact INB|]; unfold ds_fkblkA; cbn [AB.ab_addr AB.ab_size];
                rewrite SZ; lia|].
        split; [unfold winVA; rewrite EV; unfold SAU_V_SIZE in *; lia| rewrite A8; lia].
  Qed.

  

  Lemma arm_close_warm_spillSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s (m m' : mem) (c c' : vmc) LA LBL errv W LOW
      (lo lo' mid : list byte) (sv : list word),
    actx_siteA (arm_ctxA F FB) -> MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    win_vs (arm_ctxA F FB) LOW W -> ac_lo (arm_ctxA F FB) + 4096 <= LOW -> LOW <= ac_sp (arm_ctxA F FB) ->
    VAT psegsAUS m' (V_A (arm_ctxA F FB)) c' -> vm_rel hp (ac_pay (arm_ctxA F FB)) (ac_cfg (arm_ctxA F FB)) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB) -> 0 <= FB -> dfkA FB m ->
    dframeA F FB lo mid sv m ->
    disjoint_from W (ac_s1 F + 96) (Z.of_nat (cells_size (C8 (wz FB) :: CB 16 mid :: map C8 sv))) ->
    rw_cells psegsAUS m' (ac_s1 F) [CB 96 lo'] ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d' s m' c' LA LBL errv
    /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' /\ dfkA FB m' /\ dframeA F FB lo' mid sv m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s m m' c c' LA LBL errv W LOW lo lo' mid sv AOK MO MU WM MI' HW HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN EST FBV F0 DK DF DJ N.
    destruct (arm_close_warmSA (arm_ctxA F FB) RNG d d' s m m' c c' LA LBL errv W LOW AOK MO MU WM MI' HW HL1 HL2
                V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST) as (MO' & PR).
    split; [exact MO'|]. split; [exact PR|]. split.
    - exact (dfkA_presSA F FB m m' FBV F0 DK PR).
    - exact (dframeA_respillSA F FB lo lo' mid sv W m m' DF MU DJ N).
  Qed.
End ArmSpillKitSA.
