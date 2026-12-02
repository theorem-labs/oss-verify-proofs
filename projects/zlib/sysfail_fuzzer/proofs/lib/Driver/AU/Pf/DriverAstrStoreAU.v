(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Section Store.
  Context {rc:runConstT}.
  Lemma frame_store_low : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d : DS) (s : PStateA) (m m' : mem) (c : vmc),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F, ac_s1 F + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\
    dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c OK SP BL _ MC FK MU WM MI.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & STK
                      & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & GZ).
    pose proof OK as (_ & AL & ROOM & TOP & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & VIM & _).
    pose proof (QueryStackAU.v_belowA F (actx_okA_site F OK)) as VL.
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
    unfold SAU_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
    set (W := [(ac_s1 F, ac_s1 F + 120)]) in *.
    assert (HW : ASpKitSAU.win_vs F (ac_lo F + 4096) W).
    { constructor; [right; cbn [fst snd]; lia|constructor]. }
    assert (AM : ASpKitSAU.win_amem W).
    { eapply ASpKitSAU.win_vs_amem; [exact HW|exact RV|unfold HIGHMEM_LO; lia|lia]. }
    assert (BELOW : forall a n, a + n <= ac_s1 F -> disjoint_from W a n).
    { intros a n B. unfold W. cbn [disjoint_from]. split; [left; exact B|exact I]. }
    assert (DJI : forall a n, a + n <= V_A F -> disjoint_from W a n).
    { intros a n B. apply BELOW. unfold SAU_V_SIZE in VL; lia. }
    assert (ST:stk psegsAUS m' (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact STK|lia|exact WM]).
    assert (FBND : 0 <= FB /\ FB + 1024 <= ATOP).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024)) in BL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BL; lia. }
    assert (DFB : disjoint_from W FB 864) by (apply BELOW; lia).
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { apply ASpKitSAU.disjoint_from_band; [exact AM| |];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia. }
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
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BL)) as SITE.
    assert (WA:warmA (arm_ctxA F FB) W []) by (apply (ASpCloseSAU.warmA_of_vsSAU (arm_ctxA F FB) (ac_lo F+4096));[exact HW|apply Z.le_refl]).
    split.
    - eapply (minvc_close_armA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell) (arm_ctxA F FB) RNG d d s s m m' W [] c c LA LBL errv MO SITE MU WM WA);
        try eassumption;try reflexivity.
      + intros iv [].
      + eapply (ASpPresSAU.sys_cells_imgSAU W m m' _);[unfold MemInvAo in MO;tauto|exact MU|]. apply DJI;img_below.
      + eapply (ASpPresSAU.sbufs_cellsA_img W m m');[|exact MU|];[unfold MemInvAo in MO;tauto|apply DJI;img_below].
    - split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dfkA_keepSA;eassumption|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|eapply (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' W [] HP SITE MU WM WA)];[intros a H;right;exact H|intros iv []].
  Qed.
  Lemma frame_store : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d : DS) (s : PStateA) (m m' : mem) (c : vmc),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F + 104, ac_s1 F + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\
    dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c OK SP BK FP MC DK MU WM MI.
    eapply frame_store_low; try eassumption. refine (munch_weaken _ _ _ _ _ MU).
    intros a. cbn [outside];intuition lia.
  Qed.
  Lemma real_store : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d : DS) (s : PStateA) (m m' : mem) (c : vmc),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F + 112, ac_s1 F + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\
    dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c OK SP BK FP MC DK MU WM MI.
    eapply frame_store; try eassumption. refine (munch_weaken _ _ _ _ _ MU).
    intros a. cbn [outside];intuition lia.
  Qed.
End Store.
