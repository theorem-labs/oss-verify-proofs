(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitMidZcA3.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (zc item 3): the zc twin of ZdInitMidA3 (                 , then by hand): zcalloc / zcfree, no header, errno's cell beside          's. NEW. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): AFTER WINDOW (U's ZdInit2U AFTER_P with its
   zalloc): at prev's zalloc call, the hook step (ZdInitHookZcA1.hook_stepA), then A_di3F.adiA_p (prev := P, on to head's
   call), then ZdInitMidZcA2.after_hA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_diStmt A_dikitF A_di3F A_d2wStmt ZdEndA2 ZdEndA4 ZdInitLibZcA ZdInitHookZcA1 ZdInitMidZcA0 ZdInitOkA2 ZdInitMidZcA1 ZdInitMidZcA2 ZdStmtA ZdInitPostZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelU ZdInitHookU ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (aef_bit (d_sched32 d) (sched_ext (d_cfg d))).

Section AfterP.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).
  (** a live fake frame is 64-aligned and a multiple of 64 long (ZdInitOkZcA3's) *)
  Hypothesis HFKB : forall L RNG st LB (m : mem) c F n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

  Theorem after_pA {jz0 jz1 : list byte} : forall (L : alayout) (RNG0 RNG2 : footprint) (d : DS) (ps0 ps2 : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m2 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 : aptrA) (A0 : Z) (ow : og) (body j8 : list byte) (bz : ablock)
      (y5 y6 y7 y10 y13 y14 y15 y16 y17 y22 y25 y28 y29 y30 y31 : word),
    Deflate.di_bad level Z_DEFLATED wb ml strat = false ->
    BITx d (d_alloc_n d) = false -> BITx d (ZdInitModelU.tk1 (d_alloc_n d)) = ZdInitLibZcA.isnoneA ow ->
    0 <= d_alloc_n d -> d_alloc_n d + A_d2wStmt.D2W_TICKS < 2^31 -> ids_ok (d_blocks d) (d_alloc_n d) ->
    LibRepA.lbl_relA (d_blocks d) LBL -> 0 <= d_sched32 d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    A_diStmt.adiA_geo sp lo pv -> A_diStmt.adiA_fp RNG2 sp pv -> A_diStmt.adiA_sgeo sp lo pv (A0) ->
    A_diStmt.adiA_sfp RNG2 (A0) ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> frm0 fc ->
    rng RNG0 lo (al_top L - lo) -> rng RNG0 (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> ZdInitLibZcA.hook_ciZ CI ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; r] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ZcStmtA.ZC_DMALLOCS ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS ->
    In bz (map to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz ->
    (* the state at the window's zalloc return, on to prev's call *)
    ZdInitMidZcA0.midA AI L RNG0 RNG2 ps0 ps2 LB LBL FK
      (ZdInitLibZcA.onlA ow (WSx wb * 2) ++ [(p0, A0, 1 * 5968)]) m m2 sp lo pv ->
    ZdInitLibZcA.aefE m2 (sd_alloc_n d (ZdInitModelU.tk2 (d_alloc_n d))) ->
    A_diStmt.adiA_frame sp m2 (C8 (wz (A0 + 132))) (CB 8 j8)
      (C8 (wz (shadow_of (A0 + 8)))) (C8 (wz (A0 + 8))) (C8 (wz (shadow_of (A0 + 96))))
      (C8 (wz strat)) (C8 (wz (Deflate.di_level level))) (C8 (wz ml)) (C8 (wz pv))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegs m2 pv [CB 48 jz0] ->
    rw_cells psegs m2 (pv + 48) (A_diStmt.adi_strm 0 (A0) AddrA.f_zcalloc AddrA.f_zcfree 0) ->
    rw_cells psegs m2 (pv + 88) [CB 24 jz1] ->
    rw_cells psegs m2 (A0) (A_diStmt.adi_s2 body pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml
                                   (ZdInitLibZcA.ovalA ow)) ->
    length body = 5968%nat ->
    ZIface.init_u32 (ZdInitCellU.bor body) 172 0 = 0 -> ZIface.init_u32 (ZdInitCellU.bor body) 5928 0 = 0 ->
    shz0 psegs m2 (A0) 5968 ->
    ZdInitLibZcA.obodyA m2 ow (Z.to_nat (WSx wb * 2)) ->
    (* the z_stream's slice at the call's entry *)
    ZdStmtA.slice_okA RNG0 m pv 112 ->
    (forall ds zr, ZdInitModelU.di_res G0 (BITx d) (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d)
                     (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds) ->
    implMDA RNG2
      (bindD (RP ((ZdInitModelHzU.zev_of_r req_zc) (BITx d (ZdInitModelU.tk2 (d_alloc_n d))) (ZdInitModelU.tk2 (d_alloc_n d))
                                     (WSx wb) 2
                  :: (ZdInitModelHzU.zev_of_r req_zc) (BITx d (ZdInitModelU.tk3 (d_alloc_n d))) (ZdInitModelU.tk3 (d_alloc_n d))
                                        (HSx ml) 2
                  :: (ZdInitModelHzU.zev_of_r req_zc) (BITx d (ZdInitModelU.tk4 (d_alloc_n d))) (ZdInitModelU.tk4 (d_alloc_n d))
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
         (sd_blocks d (ZdInitLibZcA.onbA ow (ZdInitModelU.tk1 (d_alloc_n d)) (WSx wb * 2)
                       ++ [(Z.to_N (d_alloc_n d), (p0, 1 * 5968))] ++ d_blocks d)))
      ps2
      (ZdInitPostZcA.d2z_post0A AI ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK
         lo pv m)
      (MS (mkR (wz A_diStmt.A_DI_RA_P) (wz (sp - 176)) gp (wz RATP_A) y5 y6 y7 (wz (pv + 48)) (wz (pv + 64)) y10
               (wz (WSx wb)) (wz 2) y13 y14 y15 y16 y17
               (wz (A0)) (wz (shadow_of (pv + 64))) (wz (pv + 80)) (wz (A0 + 96)) y22
               (wz (shadow_of (A0 + 132))) (wz (shadow_of (pv + 80))) y25 (wz SHB) (wz (shadow_of (pv + 48)))
               y28 y29 y30 y31)
          FR (wz ZcHookA.A_ZCALLOC) fc None m2 (seg_rom psegs)).
  Proof.
    intros L RNG0 RNG2 d ps0 ps2 LB LBL FK m m2 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 A0 ow body j8 bz y5 y6 y7 y10 y13 y14 y15 y16 y17 y22 y25 y28 y29 y30 y31
      DB B0 B1 AN0 AN1 IDS LREL SCH CFGd GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS
      IZ Z1 Z2 MID AEF2 FR2 ZS0 ZSW ZS88 DS2 LEN0 SS0 MT0 SHS2 OBW SLE DHO.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibZcA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
    assert (WSR : 512 <= WS <= 2 ^ 15)
      by (unfold WS; rewrite Z.shiftl_1_l; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 5968 <= lo \/ sp <= A0)) in SST.
    change (id (pv + 112 <= A0 \/ A0 + 5968 <= pv)) in SPV.
    pose proof MID as (HP2 & SO2 & LE2 & MI2 & RT2 & ST2 & SZ2 & CFG2 & SHE2 & SHZ2 & KEEP2).
    set (NL2 := ZdInitLibZcA.onlA ow (WS * 2) ++ [(p0, A0, 1 * 5968)]) in *.
    set (LH2 := map to_ablock (NL2 ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NL2 ++ LB ++ LBL) -> In (to_ablock b) LH2)
      by (intros b Hb; unfold LH2; apply in_or_app; left; apply in_map; exact Hb).
    assert (INS : In (p0, A0, 1 * 5968) NL2) by (unfold NL2; apply in_or_app; right; left; reflexivity).
    (* ===== prev's zalloc: the hook step ===== *)
    unfold A_diStmt.adiA_frame in FR2.
    match type of FR2 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 176, FC); (pv, [CB 48 jz0]);
                   (pv + 48, A_diStmt.adi_strm 0 (A0) AddrA.f_zcalloc AddrA.f_zcfree 0);
                   (pv + 88, [CB 24 jz1]);
                   (A0, A_diStmt.adi_s2 body pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibZcA.ovalA ow))]
                  ++ ZdInitMidZcA1.oclA ow (Z.to_nat (WS * 2))) end.
    assert (FCL : Forall (fun c => rw_cells psegs m2 (fst c) (snd c)
                                   /\ ((exists blk, In blk LH2 /\ ab_addr blk <= fst c
                                                    /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                                       \/ (sp - 176 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL).
    { unfold CL. apply Forall_app. split.
      - assert (BZ : In bz LH2) by exact (ZdInitMidZcA0.in_bzA _ LB LBL FK bz IZ).
        apply Forall_cons; [split; [exact FR2| right; cbn; lia]|].
        apply Forall_cons; [split; [exact ZS0| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [split; [exact ZSW| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [split; [exact ZS88| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [| apply Forall_nil]. split; [exact DS2|]. left.
        exists (to_ablock (p0, A0, 1 * 5968)). split; [apply INL; apply in_or_app; left; exact INS|].
        cbn [fst snd]. rewrite (ZdInitLibZcA.adi_s2_sizeA body). cbn. lia.
      - apply ZdInitMidZcA1.ocl_entryA; [exact OBW|]. intros p A b E. rewrite Z2Nat.id by lia. apply INL.
        apply in_or_app; left. unfold NL2. rewrite E. apply in_or_app; left; left; reflexivity. }
    set (D2 := sd_blocks d (ZdInitLibZcA.onbA ow (ZdInitModelU.tk1 n) (WS * 2)
                            ++ [(Z.to_N n, (p0, 1 * 5968))] ++ d_blocks d)).
    (* the z_stream's block lies below the allocator's top, so below the stack *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP2
                  (ZdInitMidZcA0.in_bzA _ LB LBL FK bz IZ)) as (_ & _ & BZA).
    assert (PVL : pv + 112 <= lo) by lia.
    eapply (ZdInitHookZcA1.hook_stepZ AI RESV (ZdInitModelU.tk2 n) L RNG2 D2 ps2 LH2 m2) with (CL := CL)
      (SH := [(A0, 5968)]).
    - exact HP2.
    - exact RV.
    - exact HCI.
    - exact MI2.
    - exact ST2.
    - exact LOA.
    - unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact U1.
    - exact (proj1 (proj2 (proj2 ZdInitHookZcA1.di_ras_inZ))).
    - rewrite unsigned_lit by (unfold amem_rng, SHB, HIGHMEM_LO in PVR; lia). lia.
    - lia.
    - exact RT2.
    - exact AEF2.
    - exact SCH.
    - rewrite TK2. lia.
    - exact CFGd.
    - lia.
    - lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX. lia.
    - lia.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE2 FSTK).
    - exact (proj1 FP).
    - exact FCL.
    - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd].
      split; [exact SHS2|].
      split; [exists (to_ablock (p0, A0, 1 * 5968)); split; [apply (INL (p0, A0, 1 * 5968)); apply in_or_app; left;
                                                               exact INS| cbn; lia]|].
      split; [lia| lia].
    - (* ===== prev's outcome, then prev := P and on to head ===== *)
      intros op ps3 RNG3 m3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOP LE23 HP3 SO3 OBP AEF3 MI3 ST3 RT3 HPR FCL3 FSH3.
      assert (B2 : BITx d (ZdInitModelU.tk2 n) = ZdInitLibZcA.isnoneA op) by (rewrite BOP; reflexivity).
      pose proof (ZdInitMidZcA0.inv_hookA AI L RNG0 RNG2 RNG3 ps0 ps2 ps3 LB LBL FK NL2
                    (ZdInitLibZcA.onlA op ((WS * 2))) m m2 m3 sp lo pv bz MID HP3 SO3 LE23 MI3 RT3 ST3 HPR IZ Z1 Z2
                    PV8 ltac:(lia) LOA ltac:(lia) SP47 SP16) as MID3.
      unfold CL in FCL3. apply Forall_app in FCL3 as [FCa FW].
      apply Forall_cons_iff in FCa as [FR3 FCa]. apply Forall_cons_iff in FCa as [ZS0_3 FCa].
      apply Forall_cons_iff in FCa as [ZSW3 FCa]. apply Forall_cons_iff in FCa as [ZS88_3 FCa].
      apply Forall_cons_iff in FCa as [DS3 _].
      pose proof (ZdInitMidZcA1.ocl_backA m2 m3 ow _ OBW FW) as OBW3.
      apply Forall_cons_iff in FSH3 as [SHS3 _]. cbn [fst snd] in FR3, ZS0_3, ZSW3, ZS88_3, DS3, SHS3.
      pose proof MID3 as (HP3' & _ & _ & _ & _ & _ & _ & _ & _ & SHZ3 & _).
      assert (FP3 : A_diStmt.adiA_fp RNG3 sp pv).
      { destruct FP as (F1 & F2 & F3 & F4).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE23 F1) (conj (ITreeAU2.rng_fp_le _ _ _ _ LE23 F2)
                 (conj (ITreeAU2.rng_fp_le _ _ _ _ LE23 F3) (ITreeAU2.rng_fp_le _ _ _ _ LE23 F4)))). }
      assert (SFP3 : A_diStmt.adiA_sfp RNG3 (A0)).
      { destruct SFP as (F1 & F2).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE23 F1) (ITreeAU2.rng_fp_le _ _ _ _ LE23 F2)). }
      assert (ED : sd_blocks D2 (ZdInitLibZcA.onbA op (ZdInitModelU.tk2 n) ((WS * 2)) ++ d_blocks D2)
                   = sd_blocks d (ZdInitLibZcA.onbA op (ZdInitModelU.tk2 n) (WS * 2)
                                  ++ ZdInitLibZcA.onbA ow (ZdInitModelU.tk1 n) (WS * 2)
                                  ++ [(Z.to_N n, (p0, 1 * 5968))] ++ d_blocks d)).
      { unfold D2. rewrite ZdEndA4.d_blocks_sdA, ZdEndA4.sd_blocks_sdA. reflexivity. }
      rewrite ED. clear ED.
      rewrite (ret_pc_even A_diStmt.A_DI_RA_P) by (unfold A_diStmt.A_DI_RA_P; lia).
      assert (OVP : 0 <= ZdInitLibZcA.ovalA op < 2^64).
      { destruct op as [[[pp ap] bp]|]; cbn [ZdInitLibZcA.ovalA]; [| lia].
        destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pp, ap, (WS * 2)) HP3
                    ltac:(apply in_or_app; left; left; reflexivity)) as (K & _ & T & _).
        unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in K.
        lia. }
      apply A_zallocA.implMDA_prefix.
      eapply (A_di3F.adiA_p_ok RNG3 FR fc sp lo pv (A0) _ m3 AddrA.f_zcalloc AddrA.f_zcfree 0
                (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) (ZdInitLibZcA.ovalA ow)
                (ZdInitLibZcA.ovalA op) body j8 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP3| exact SGEO| exact SFP3| exact ST3| exact MI3| exact RT3| exact FR3| exact ZSW3
        | exact SHZ3| exact DS3| exact SHS3| lia| reflexivity| lia| exact WB9| exact MLR| exact OVP| ].
      intros m4 MU4 WM4 MI4 RT4 ST4 FR4 ZSW4 SHZ4 DS4 SHS4.
      apply evtF_done.
      (* the stores: the frame, the state's prev field *)
      assert (INS3 : In (p0, A0, 1 * 5968) (ZdInitLibZcA.onlA op ((WS * 2)) ++ NL2))
        by (apply in_or_app; right; exact INS).
      assert (FW4 : Forall (fun iv => (exists p A k, In (p, A, k) (ZdInitLibZcA.onlA op ((WS * 2)) ++ NL2)
                                                     /\ A <= fst iv /\ snd iv <= A + k)
                                      \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                       [(sp - 176, sp); (A0 + 112, A0 + 120)]).
      { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists p0, A0, (1 * 5968); split; [exact INS3| cbn [fst snd]; lia]|].
        apply Forall_nil. }
      pose proof (ZdInitMidZcA0.inv_munchA AI L RNG0 RNG3 ps0 ps3 LB LBL FK _ m m3 m4 sp lo pv bz _ MID3 MU4 WM4 MI4 RT4
                    ST4 FW4 IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) SP47) as MID4.
      assert (AEF3' : ZdInitLibZcA.aefE m3 (sd_alloc_n d (ZdInitModelU.tk3 n))) by exact AEF3.
      assert (AEF4 : ZdInitLibZcA.aefE m4 (sd_alloc_n d (ZdInitModelU.tk3 n))).
      { apply (ZdInitLibZcA.aefE_munchI _ m3 m4 _ AEF3' MU4 WM4).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      assert (DJP : forall k, 0 <= k <= 112 -> disjoint_from [(sp - 176, sp); (A0 + 112, A0 + 120)] pv k).
      { intros k K. unfold id in PVS, SPV. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegs _ m3 m4 _ _ ZS0_3 MU4 WM4 ltac:(apply DJP; cbn; lia)) as ZS0_4.
      pose proof (rw_cells_transport psegs _ m3 m4 _ _ ZS88_3 MU4 WM4
                    ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS, SPV; repeat split; try exact I; lia))
        as ZS88_4.
      assert (FWX : Forall (fun iv => (exists blk, In blk ([(p0, A0, 1 * 5968)] ++ LB ++ LBL)
                                                   /\ ab3_addr blk <= fst iv /\ snd iv <= ab3_addr blk + ab3_size blk)
                                      \/ ATOP <= fst iv)
                       [(sp - 176, sp); (A0 + 112, A0 + 120)]).
      { apply Forall_cons; [right; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists (p0, A0, 1 * 5968); split; [left; reflexivity|];
                            unfold ab3_addr, ab3_size; cbn [fst snd]; lia|].
        apply Forall_nil. }
      assert (OBP4 : ZdInitLibZcA.obodyA m4 op (Z.to_nat (WS * 2))).
      { eapply (ZdInitMidZcA0.obody_munchA AI _ _ _ _ FK m3 m3 m4 op ((WS * 2)) _ _ HP3'); [| exact OBP| | exact MU4
                                                                                     | exact WM4].
        - exists [], (NL2 ++ LB ++ LBL). split; [rewrite <- !app_assoc; reflexivity|].
          eapply Forall_impl; [| exact FWX]. intros iv [(blk & IB & Q1 & Q2)|X]; [left| right; exact X].
          exists blk. split; [| exact (conj Q1 Q2)]. cbn [app].
          unfold NL2. rewrite <- !app_assoc. apply in_or_app; right. exact IB.
        - unfold req_zc. rewrite Z2Nat.id by lia. lia. }
      assert (OBW4 : ZdInitLibZcA.obodyA m4 ow (Z.to_nat (WS * 2))).
      { eapply (ZdInitMidZcA0.obody_munchA AI _ _ _ _ FK m3 m3 m4 ow (WS * 2) _ _ HP3'); [| exact OBW3| | exact MU4
                                                                                      | exact WM4].
        - exists (ZdInitLibZcA.onlA op ((WS * 2))), ([(p0, A0, 1 * 5968)] ++ LB ++ LBL).
          split; [unfold NL2; rewrite <- !app_assoc; reflexivity|].
          eapply Forall_impl; [| exact FWX]. intros iv [(blk & IB & Q1 & Q2)|X]; [left| right; exact X].
          exists blk. split; [| exact (conj Q1 Q2)]. apply in_or_app; right. exact IB.
        - rewrite Z2Nat.id by lia. lia. }
      exact (ZdInitMidZcA2.after_hA AI RESV HFKB L RNG0 RNG3 d ps0 ps3 LB LBL FK m m4 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               FR fc lo sp pv level wb ml strat p0 A0 ow op body bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               DB B0 B1 B2 AN0 AN1 IDS LREL SCH CFGd GEO FP3 SGEO SFP3 LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1
               TRS IZ Z1 Z2 MID4 AEF4 FR4 ZS0_4 ZSW4 ZS88_4 DS4 LEN0 SS0 MT0 SHS4 OBW4 OBP4 SLE DHO).
  Qed.
End AfterP.
