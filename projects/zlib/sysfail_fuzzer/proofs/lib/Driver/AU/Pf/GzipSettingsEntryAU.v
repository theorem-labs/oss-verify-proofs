(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSettingsBranchAU GzipRuntimePinAU GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzSetparamsSAU LibRepFullA ZtRepA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseDepthA LibRepAP SAU_s0kit GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSetparamsS.
Import ListNotations.
Local Open Scope Z_scope.
Module State := SAU_A53_state.
Module B := GzipSettingsBranchAU.
Module G := GzCallInstSAU.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module BL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module SL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module DD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module ID := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module TD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.
Section Call.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation lr := LibRepFullA.librepFullA.
  Local Notation hp := LR.hpA.
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation gd := GzRepsCAU.gz_defrepCA.
  Local Notation gi := GzRepsCAU.gz_infrepCA.
  Local Notation gr := GzRhinvCAU.gz_rhinvCA.
  Local Notation depth := DriverCloseDepthA.depth.
  Local Notation ticks := GzSetparamsS.GZSETPARAMS_TICKS.
  Local Notation block_law := (BL.LR_BLKS_lawA_ok DD.srep_defA ID.srep_infA TD.trepA TD.tfpA gd gi gr).
  Local Notation slot_law := (SL.LR_GZ_REP_LAW_A_ok DD.srep_defA ID.srep_infA TD.trepA TD.tfpA gd gi gr).

  Theorem prepare F FB R (d : ds44) s m c sv fc slot g pv :
    State.ctx53 resv F FB sv -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
    dinv d -> d_alloc_n d + 32 < 2^31 -> frm0 fc -> DriverRuntimeKitA.kit m -> State.gzslot53 d c slot g pv ->
    exists LA LBL errv, Inv.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c LA LBL errv /\
      GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m (w44 RATP_A) /\
      GzSetparamsSAU.gzsp_handleA gd gi gr m d LBL pv g /\
      write_prekit44 AI resv depth ticks (ac_L F) R m s d (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB))
        (w44 B.params_return) (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F).
  Proof.
    intros (OK & ESP & BK & NS & RSV) FP MC DI BUD FR KIT SLOT.
    destruct (proj1 (Inv.MemInvAc_iff lr hp AI _ _ _ _ _ _) MC) as (LA & LBL & errv & INV).
    exists LA, LBL, errv. split; [exact INV|]. pose proof INV as (_ & _ & _ & _ & _ & HEAP & _).
    pose proof (proj2 (proj1 KIT)) as PIN.
    assert (RT : G.gzc_rt_cellsA m).
    {  unfold Inv.MemInvAo in INV; tauto. }
    assert (PE : P.penvA R m) by (unfold Inv.MemInvAo in INV; tauto).
    pose proof (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 PE) (proj2 PE))) as PREFIX.
    split; [exact (GzipRuntimePinAU.make_pin _ _ _ _ PIN PREFIX (proj2 KIT))|]. split.
    - exact (SAU_A44_write_pre.write_handle44 lr gd gi gr hp AI F FB R d s m c LA LBL errv slot g pv slot_law INV DI SLOT).
    - assert (D : 0 < depth /\ depth <= ARM_STACK_A-SAU_DS_FRAME)
        by (split; [apply Z.ltb_lt|apply Z.leb_le]; vm_compute; reflexivity).
      pose proof (proj1 OK) as AL.
      assert (SA : ac_s1 F mod 16 = 0) by (unfold SAU_DS_FRAME in ESP; Z.div_mod_to_equations; lia).
      pose proof (GzArmCallSAU.minv_gz_call_preA resv lr hp AI RtCellsA.rt_cellsA (fun _ H => H)
        F FB R d s m c LA LBL errv (ac_s1 F) depth ticks (w44 B.params_return) fc
        OK ESP FP INV (fun m0 d0 ps la lb L => proj2 (block_law m0 d0 ps la lb L)) DI ltac:(unfold ticks; lia)
        RSV (proj1 D) ltac:(lia) (Z.le_refl _) SA eq_refl FR
        (GzCallAU.gz_locale_pin_okA _ _ _ _ (proj1 PIN))) as PRE.
      unfold write_prekit44. unfold GzCallAU.gz_call_preA, GzCallAU.gz_dpreA in PRE |- *.
      destruct PRE as [(HE & LB & ND & AUX & AB & SYS & EP & SC & LO & MI & RT0 & GS & SZ & SW & FP0 & ER) XP].
      split; [|exact XP]. repeat first [assumption | split].
  Qed.
End Call.
