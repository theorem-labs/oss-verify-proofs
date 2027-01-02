(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_diStmtS A_dikitFS A_di3FS A_d2wStmt ZdEndA2 ZdEndA4 ZdInitLibA ZdInitHookA1 ZdInitMidA0 ZdInitOkA2 ZdInitMidA1 ZdInitMidA3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitModelU ZdInitHookU ZdEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (aef_bit (d_sched32 d) (sched_ext (d_cfg d))).

Section AfterW.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

  Theorem after_wA : forall (L : alayout) (RNG0 RNG1 : footprint) (d : DS) (ps0 ps1 : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m1 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 : aptrA) (A0 : Z) (body j8 j32 : list byte) (bz : ablk3)
      (y5 y6 y7 y10 y13 y14 y15 y16 y17 y21 y22 y28 y29 y30 y31 : word),
    Deflate.di_bad level Z_DEFLATED wb ml strat = false ->
    BITx d (d_alloc_n d) = false ->
    0 <= d_alloc_n d -> d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> ids_ok (d_blocks d) (d_alloc_n d) ->
    LibRepA.lbl_relA (d_blocks d) LBL -> 0 <= d_sched32 d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_fp RNG1 sp pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_sgeo sp lo pv (A0 + 32) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_sfp RNG1 (A0 + 32) ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> frm0 fc ->
    rng RNG0 lo (al_top L - lo) -> rng RNG0 (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_ciA CI ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_FREE_RAS ->
    In bz LB -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitMidA0.midA AI L RNG0 RNG1 ps0 ps1 LB LBL FK [(p0, A0, 32 + 1 * 5968)] m m1 sp lo pv ->
    aef_cells psegsAS PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (ZdInitModelU.tk1 (d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_frame sp m1 (C8 (wz (A0 + 32 + 132))) (CB 8 j8)
      (C8 (wz (shadow_of (A0 + 32 + 8)))) (C8 (wz (A0 + 32 + 8))) (CB 8 j32)
      (C8 (wz strat)) (C8 (wz (Deflate.di_level level))) (C8 (wz ml)) (C8 (wz pv))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegsAS m1 pv [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegsAS m1 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm 0 (A0 + 32) AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0) ->
    rw_cells psegsAS m1 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    rw_cells psegsAS m1 (A0 + 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_s1 body pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) ->
    length body = 5968%nat ->
    
    ZIface.init_u32 (ZdInitCellU.bor body) 172 0 = 0 -> ZIface.init_u32 (ZdInitCellU.bor body) 5928 0 = 0 ->
    shz0 psegsAS m1 (A0 + 32) 5968 ->
    (forall ds zr, ZdInitModelU.di_res G0 (BITx d) (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d)
                     (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds) ->
    implMDA RNG1
      (bindD (RP (ZdInitHookU.zev_of (BITx d (ZdInitModelU.tk1 (d_alloc_n d))) (ZdInitModelU.tk1 (d_alloc_n d))
                                     (WSx wb) 2
                  :: ZdInitHookU.zev_of (BITx d (ZdInitModelU.tk2 (d_alloc_n d))) (ZdInitModelU.tk2 (d_alloc_n d))
                                        (WSx wb) 2
                  :: ZdInitHookU.zev_of (BITx d (ZdInitModelU.tk3 (d_alloc_n d))) (ZdInitModelU.tk3 (d_alloc_n d))
                                        (HSx ml) 2
                  :: ZdInitHookU.zev_of (BITx d (ZdInitModelU.tk4 (d_alloc_n d))) (ZdInitModelU.tk4 (d_alloc_n d))
                                        (LBSx ml) 4
                  :: (if ZdInitModelU.anyd (BITx d) (d_alloc_n d)
                      then ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk4 (d_alloc_n d)))
                                                           (ZdInitModelU.tk4 (d_alloc_n d)))
                           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk3 (d_alloc_n d)))
                                                              (ZdInitModelU.tk3 (d_alloc_n d)))
                           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk2 (d_alloc_n d)))
                                                              (ZdInitModelU.tk2 (d_alloc_n d)))
                           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk1 (d_alloc_n d)))
                                                              (ZdInitModelU.tk1 (d_alloc_n d)))
                           ++ [ZF (Z.to_N (d_alloc_n d))]
                      else [])))
             (fun _ => bindD (DslPrimD.modify (fun d0 => sd_alloc_n d0 (ZdInitModelU.tk5 (d_alloc_n d))))
                             (fun _ => DslPrimD.ret (ZdInitModelU.di_res G0 (BITx d)
                                                       (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d)
                                                       (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml
                                                       (Deflate.di_level level) strat)))
         (sd_blocks d ([(Z.to_N (d_alloc_n d), (p0, 32 + 1 * 5968))] ++ d_blocks d)))
      ps1
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.d2w_postA AI ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK lo
         pv wb m)
      (MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.A_DI_RA_W) (wz (sp - 176)) gp (wz RATP_A) y5 y6 y7 (wz (pv + 48)) (wz (pv + 64)) y10
               (wz (WSx wb)) (wz 2) y13 y14 y15 y16 y17
               (wz (A0 + 32)) (wz (shadow_of (pv + 64))) (wz (pv + 80)) y21 y22
               (wz (shadow_of (A0 + 32 + 132))) (wz (shadow_of (pv + 80))) (wz (shadow_of (A0 + 32 + 80))) (wz SHB)
               (wz (shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.A_FA_ZALLOC) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros L RNG0 RNG1 d ps0 ps1 LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 A0 body j8 j32 bz y5 y6 y7 y10 y13 y14 y15 y16 y17 y21 y22 y28 y29 y30 y31
      DB B0 AN0 AN1 IDS LREL SCH CFGd GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS
      IZ Z1 Z2 MID AEF1 FR1 ZS0 ZSW ZS88 DS1 LEN0 SS0 MT0 SHS1 DHO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dikitFS.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
    assert (WSR : 512 <= WS <= 2 ^ 15)
      by (unfold WS; rewrite Z.shiftl_1_l; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 32 + 5968 <= lo \/ sp <= A0 + 32)) in SST.
    change (id (pv + 112 <= A0 + 32 \/ A0 + 32 + 5968 <= pv)) in SPV.
    pose proof MID as (HP1 & SO1 & LE1 & MI1 & RT1 & ST1 & SZ1 & CFG1 & SHE1 & SHZ1 & KEEP1).
    set (NL1 := [(p0, A0, 32 + 1 * 5968)]) in *.
    set (LH1 := map to_ablock (NL1 ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NL1 ++ LB ++ LBL) -> In (to_ablock b) LH1)
      by (intros b Hb; unfold LH1; apply in_or_app; left; apply in_map; exact Hb).
    assert (INS : In (p0, A0, 32 + 1 * 5968) NL1) by (left; reflexivity).
     
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_frame in FR1.
    match type of FR1 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 176, FC); (pv, [CB 48 (repeat (Z_to_bv 8 0) 48)]);
                   (pv + 48, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm 0 (A0 + 32) AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0);
                   (pv + 88, [CB 24 (repeat (Z_to_bv 8 0) 24)]);
                   (A0 + 32, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_s1 body pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)]) end.
    assert (FCL : Forall (fun c => rw_cells psegsAS m1 (fst c) (snd c)
                                   /\ ((exists blk, In blk LH1 /\ ab_addr blk <= fst c
                                                    /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                                       \/ (sp - 176 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL).
    { unfold CL.
      assert (BZ : In (to_ablock bz) LH1) by (apply INL; apply in_or_app; right; apply in_or_app; left; exact IZ).
      destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      apply Forall_cons; [split; [exact FR1| right; cbn; lia]|].
      apply Forall_cons; [split; [exact ZS0| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZSW| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZS88| left; exists (to_ablock (pz, Az, nz)); split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [| apply Forall_nil]. split; [exact DS1|]. left.
      exists (to_ablock (p0, A0, 32 + 1 * 5968)). split; [apply INL; apply in_or_app; left; exact INS|].
      cbn [fst snd]. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.adi_s1_sizeA body). cbn. lia. }
    set (D1 := sd_blocks d ([(Z.to_N n, (p0, 32 + 1 * 5968))] ++ d_blocks d)).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitHookA1.hook_stepA AI RESV (ZdInitModelU.tk1 n) L RNG1 D1 ps1 LH1 m1) with (CL := CL)
      (SH := [(A0 + 32, 5968)]).
    - exact HP1.
    - exact RV.
    - exact HCI.
    - exact MI1.
    - exact ST1.
    - exact LOA.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact U1.
    - exact RT1.
    - exact AEF1.
    - exact SCH.
    - rewrite TK1. lia.
    - exact CFGd.
    - lia.
    - lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX. lia.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE1 FSTK).
    - exact (proj1 FP).
    - exact FCL.
    - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd].
      split; [exact SHS1|].
      split; [exists p0, A0, (32 + 1 * 5968); split; [apply (INL (p0, A0, 32 + 1 * 5968)); apply in_or_app; left; exact INS
                                                       | lia]|].
      split; [lia| split; [exact S8| lia]].
    -  
      intros ow ps2 RNG2 m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOW LE12 HP2 SO2 OBW AEF2 MI2 ST2 RT2 HPR FCL2 FSH2.
      assert (B1 : BITx d (ZdInitModelU.tk1 n) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.isnoneA ow) by (rewrite BOW; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitMidA0.inv_hookA AI L RNG0 RNG1 RNG2 ps0 ps1 ps2 LB LBL FK NL1
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onlA ow (req_fa WS 2)) m m1 m2 sp lo pv bz MID HP2 SO2 LE12 MI2 RT2 ST2 HPR IZ Z1 Z2
                    PV8 ltac:(lia) LOA ltac:(lia) SP47 SP16) as MID2.
      unfold CL in FCL2.
      apply Forall_cons_iff in FCL2 as [FR2 FCa]. apply Forall_cons_iff in FCa as [ZS0_2 FCa].
      apply Forall_cons_iff in FCa as [ZSW2 FCa]. apply Forall_cons_iff in FCa as [ZS88_2 FCa].
      apply Forall_cons_iff in FCa as [DS2 _].
      apply Forall_cons_iff in FSH2 as [SHS2 _]. cbn [fst snd] in FR2, ZS0_2, ZSW2, ZS88_2, DS2, SHS2.
      pose proof MID2 as (HP2' & _ & _ & _ & _ & _ & _ & _ & _ & SHZ2 & _).
      assert (FP2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_fp RNG2 sp pv).
      { destruct FP as (F1 & F2 & F3 & F4).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F1) (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F2)
                 (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F3) (ITreeAU2.rng_fp_le _ _ _ _ LE12 F4)))). }
      assert (SFP2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adiA_sfp RNG2 (A0 + 32)).
      { destruct SFP as (F1 & F2).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F1) (ITreeAU2.rng_fp_le _ _ _ _ LE12 F2)). }
      assert (ED : sd_blocks D1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onbA ow (ZdInitModelU.tk1 n) (req_fa WS 2) ++ d_blocks D1)
                   = sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onbA ow (ZdInitModelU.tk1 n) (32 + WS * 2)
                                  ++ [(Z.to_N n, (p0, 32 + 1 * 5968))] ++ d_blocks d)).
      { unfold D1. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdEndA4.d_blocks_sdA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdEndA4.sd_blocks_sdA. reflexivity. }
      rewrite ED. clear ED.
      rewrite (ret_pc_even OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.A_DI_RA_W) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.A_DI_RA_W; lia).
      assert (OVW : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.ovalA ow < 2^64).
      { destruct ow as [[[pw aw] bw]|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.ovalA]; [| lia].
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pw, aw, req_fa WS 2) HP2
                    ltac:(apply in_or_app; left; left; reflexivity)) as (K & _ & T & _).
        unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in K.
        unfold req_fa in T. lia. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_di3FS.adiA_w_ok RNG2 FR fc sp lo pv (A0 + 32) _ m2 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0
                (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.ovalA ow)
                body j8 j32 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP2| exact SGEO| exact SFP2| exact ST2| exact MI2| exact RT2| exact FR2| exact ZSW2
        | exact SHZ2| exact DS2| exact SHS2| lia| reflexivity| lia| exact WB9| exact MLR| exact OVW| ].
      intros m3 MU3 WM3 MI3 RT3 ST3 FR3 ZSW3 SHZ3 DS3 SHS3.
      apply evtF_done.
       
      assert (INS2 : In (p0, A0, 32 + 1 * 5968) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onlA ow (req_fa WS 2) ++ NL1))
        by (apply in_or_app; right; exact INS).
      assert (FW3 : Forall (fun iv => (exists p A k, In (p, A, k) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onlA ow (req_fa WS 2) ++ NL1)
                                                     /\ A <= fst iv /\ snd iv <= A + k)
                                      \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                       [(sp - 176, sp); (A0 + 32 + 96, A0 + 32 + 104)]).
      { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS2| cbn [fst snd]; lia]|].
        apply Forall_nil. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitMidA0.inv_munchA AI L RNG0 RNG2 ps0 ps2 LB LBL FK _ m m2 m3 sp lo pv bz _ MID2 MU3 WM3 MI3 RT3
                    ST3 FW3 IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) SP47) as MID3.
      assert (AEF2' : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m2 (sd_alloc_n d (ZdInitModelU.tk2 n))) by exact AEF2.
      assert (AEF3 : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m3 (sd_alloc_n d (ZdInitModelU.tk2 n))).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitOkA2.aef_cells_munchI _ m2 m3 _ AEF2' MU3 WM3).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      assert (DJP : forall k, 0 <= k <= 112 -> disjoint_from [(sp - 176, sp); (A0 + 32 + 96, A0 + 32 + 104)] pv k).
      { intros k K. unfold id in PVS, SPV. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegsAS _ m2 m3 _ _ ZS0_2 MU3 WM3 ltac:(apply DJP; cbn; lia)) as ZS0_3.
      pose proof (rw_cells_transport psegsAS _ m2 m3 _ _ ZS88_2 MU3 WM3
                    ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS, SPV; repeat split; try exact I; lia))
        as ZS88_3.
      assert (OBW3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.obodyA m3 ow (Z.to_nat (WS * 2))).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitMidA0.obody_munchA AI _ _ _ _ FK m2 m2 m3 ow (req_fa WS 2) _ _ HP2'); [| exact OBW| | exact MU3
                                                                                     | exact WM3].
        - exists [], (NL1 ++ LB ++ LBL). split; [rewrite <- !app_assoc; reflexivity|].
          apply Forall_cons; [right; cbn [fst snd]; lia|].
          apply Forall_cons; [left; exists (p0, A0, 32 + 1 * 5968); split; [left; reflexivity|];
                              unfold ab3_addr, ab3_size; cbn [fst snd]; lia|].
          apply Forall_nil.
        - unfold req_fa. rewrite Z2Nat.id by lia. lia. }
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitMidA3.after_pA AI RESV L RNG0 RNG2 d ps0 ps2 LB LBL FK m m3 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               FR fc lo sp pv level wb ml strat p0 A0 ow body j8 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               DB B0 B1 AN0 AN1 IDS LREL SCH CFGd GEO FP2 SGEO SFP2 LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1
               TRS IZ Z1 Z2 MID3 AEF3 FR3 ZS0_3 ZSW3 ZS88_3 DS3 LEN0 SS0 MT0 SHS3 OBW3 DHO).
  Qed.
End AfterW.
