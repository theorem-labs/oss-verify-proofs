(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAUS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Section ArmReadKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma v_belowA : forall F, actx_siteA F -> V_A F + SAU_V_SIZE <= ac_lo F.
  Proof using Type.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia.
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

  Lemma arm_minv_stackSA : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (k : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    ABase.ablk FB (FB + AFake_iface.fk_fsize SAU_DS_FKC) -> length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    0 <= k -> ac_lo F + 4096 <= ac_s1 F - k ->
    munch [(ac_s1 F - k, ac_s1 F)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (ac_lo F) (ac_s1 F) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m' c lo mid sv k OK SP BL LSV _ MC FR FK K LOW MU WM MI STLO.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & STK
                      & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & GZ).
    pose proof OK as (_ & AL & ROOM & TOP & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & VIM & _).
    pose proof (v_belowA F (actx_okA_site F OK)) as VL.
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
    unfold SAU_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
    set (W := [(ac_s1 F - k, ac_s1 F)]) in *.
    assert (HW : ASpKitSAU.win_vs F (ac_lo F + 4096) W).
    { constructor; [right; cbn [fst snd]; lia|constructor]. }
    assert (AM : ASpKitSAU.win_amem W).
    { eapply ASpKitSAU.win_vs_amem; [exact HW|exact RV|unfold HIGHMEM_LO; lia|lia]. }
    assert (BELOW : forall a n, a + n <= ac_s1 F - k -> disjoint_from W a n).
    { intros a n B. unfold W. cbn [disjoint_from]. split; [left; exact B|exact I]. }
    assert (DJI : forall a n, a + n <= V_A F -> disjoint_from W a n).
    { intros a n B. apply BELOW. unfold SAU_V_SIZE in VL; lia. }
    assert (DFR : disjoint_from W (ac_s1 F) 224).
    { unfold W. cbn [disjoint_from]. split; [right; lia|exact I]. }
    assert (ST : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { change (stk psegsAUS m (ac_lo F) (ac_sp F)) in STK.
      destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as [_ HI].
      eapply stk_merge; [exact STLO| |lia].
      eapply (stk_transport_disjoint psegsAUS); [exact HI|exact MU|exact WM|].
      replace (ac_sp F - ac_s1 F) with 224 by lia. exact DFR. }
    assert (FBND : 0 <= FB /\ FB + 1024 <= ATOP).
    { change (ABase.ablk FB (FB + 1024)) in BL.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BL; lia. }
    assert (DFB : disjoint_from W FB 864) by (apply BELOW; lia).
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { apply ASpKitSAU.disjoint_from_band; [exact AM| |];
        rewrite ShzArithA.shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply ASpPresSAU.stdout_file_munchA; [exact SO|exact MU|apply DJI|apply DJI]; img_below. }
    assert (SZ' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0. eapply ASpKitSAU.shz0_munch_band; [exact SZ0|exact MU|exact AM| | |]; unfold ARM_STACK_A; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply ASpKitSAU.scratch_okA_munchD; [exact SCR|reflexivity|exact MU|apply DJI; img_below ..|].
      intros b HB. assert (INB : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; exact HB).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) (arm_ctxA F FB) LA LBL m b HP INB) as (_ & _ & BR).
      apply BELOW; lia. }
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { unfold VAT. eapply ASpPresSAU.rw_cells_munchD; [exact V|exact MU|].
      rewrite vcells_size. apply BELOW. unfold VSIZE, SAU_V_SIZE in *; lia. }
    eapply (ArmFrameKitSA.arm_close_warm_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F FB RNG d d s s m m' W [] c c LA LBL errv lo mid sv);
      try eassumption; try reflexivity.
    - apply (ASpCloseSAU.warmA_of_vsSAU (arm_ctxA F FB) (ac_lo F + 4096)); [exact HW|apply Z.le_refl].
    - intros iv [].
    - intros a HA. eapply (disjoint_outside W 0 ABase.AIMG_HI); [apply DJI; unfold ABase.AIMG_HI; lia|lia].
  Qed.

End ArmReadKitSA.
