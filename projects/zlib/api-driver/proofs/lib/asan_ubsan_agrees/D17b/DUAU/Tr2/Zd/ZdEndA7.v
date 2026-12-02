(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         both twin of                  (template md5         ); made by                        ; then edited by hand *)
(*              (ASan deflate, deflateEnd's kill, part 7,           ): THE PROOF of ZdEndA4.dend_walkA, layer 1 of
   the kill: deflateEnd on the ASan image implements zliftD's deflateEnd_m at a legal stream whose four arrays are
   present. The model's head (deflateEnd_m logs the five frees), the replay split from the tick's write-back
   (implMDA_bindD), the replay walked stage by stage (ade_entryA, three ade_step2A, ade_stA), then the return
   (A_de2F.adeA_ret: strm->state = NULL and the epilogue). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_deF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  (** the z_stream's zero shadow from its block alone *)
  Lemma shz_pvA : forall L RNG st LB (m : mem) (bz : ablk3) pv,
    AHEAPa L RNG st LB m -> In (to_ablock bz) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 -> shz0 psegs m pv 112.
  Proof.
    intros L RNG st LB m bz pv HA IZ Z1 Z2 Z8.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BKz & BNz & BTz & BMz & _ & _ & SBz).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKz.
    eapply (shz0_of_ablockA m (ab3_addr bz) (ab3_size bz)); [exact SBz| lia| lia| Z.div_mod_to_equations; lia
                                                           | lia| lia| exact Z8| reflexivity| lia].
  Qed.

  (** a client address of a heap list at SP lies at or above SP, or below ATOP *)
  Lemma aclient_lt_atopA : forall L RNG st LB (m : mem) SP a,
    AHEAPa L RNG st LB m -> aclient LB SP a -> SP <= a \/ a < ATOP.
  Proof.
    intros L RNG st LB m SP a HA HC.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct HC as [H1|[(iv & IN & H2)|[(b & IN & H3)|(a' & Ha' & E)]]].
    - left. lia.
    - right. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
    - right. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (_ & _ & HB).
      lia.
    - right. subst a.
      assert (A47 : a' < 2 ^ 47).
      { destruct Ha' as [Y|[(iv & IN & Y)|(cl & A' & k' & IN & Y)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (_ & _ & HB).
          cbn in HB. lia. }
      assert (A0 : 0 <= a').
      { destruct Ha' as [Y|[(iv & IN & Y)|(cl & A' & k' & IN & Y)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (HB0 & _).
          cbn in HB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  Theorem dend_walkA_ok : dend_walkA AI RESV.
  Proof.
    unfold dend_walkA.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ds z pv opq bz kP kH kR kW kS iP iH iR iW iS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK FIMG TRS INZ Z1 Z2 Z8 OPQ ES EP EH ER EW BS BP BH BR BW NDF SSZ CELLS CHK
      STOK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    (* the five free traces *)
    rewrite Forall_forall in TRS.
    assert (T1 : In [AFREE_PC; A_DE_RA_PB] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T2 : In [AFREE_PC; AddrAU.f_deflateEnd + 0x1b8] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T3 : In [AFREE_PC; AddrAU.f_deflateEnd + 0x210] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T4 : In [AFREE_PC; AddrAU.f_deflateEnd + 0x268] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T5 : In [AFREE_PC; A_DE_RA_ST] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    clear TRS.
    (* the five ids are distinct *)
    assert (DIST : iH <> iP /\ iR <> iP /\ iR <> iH /\ iW <> iP /\ iW <> iH /\ iW <> iR
                   /\ iS <> iP /\ iS <> iH /\ iS <> iR /\ iS <> iW).
    { pose proof NDF as N0.
      apply NoDup_cons_iff in N0 as [N1 N0]. apply NoDup_cons_iff in N0 as [N2 N0].
      apply NoDup_cons_iff in N0 as [N3 N0]. apply NoDup_cons_iff in N0 as [N4 _].
      cbn [In] in N1, N2, N3, N4.
      repeat split; intros E; subst; first [ solve [ clear - N1 N2 N3 N4; tauto ] | tauto ]. }   (*                 tauto over N1..N4 first (2.04 s u) *)
    destruct DIST as (DHP & DRP & DRH & DWP & DWH & DWR & DSP & DSH & DSR & DSW).
    (* the geometry *)
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (ade_geo_fpA AI Lay RNG (psa_m st) LO LBL FK m bz kS sp lo pv HA INZ INS Z1 Z2 Z8 SSZ LOA LOS SP16 STOP FSTK
                FIMG) as (GEO & FP & PVL & BZ0 & BZT & KS0 & KST & KSL).
    pose proof GEO as (_ & _ & SPH & _).
    destruct (ade_shzA AI _ _ _ _ _ bz kS pv HA (In_LO_heapA LO LBL FK bz INZ) (In_LBL_heapA LO LBL FK kS INS) Z1 Z2 Z8 SSZ)
      as [SZP0 SZS0].
    (* the model's head: the frees logged, the replay, the tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (deflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_dend_freesA. unfold de_freesA. rewrite EP, EH, ER, EW, ES. cbn [oblkA app map].
    eapply (A_hookF.implMDA_bindD RNG (replay [ZF iP; ZF iH; ZF iR; ZF iW; ZF iS]) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA [iP; iH; iR; iW; iS] (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
         exists (m1 m' : mem) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (Z_to_bv 64 A_DE_RA_ST) (Z_to_bv 64 (sp - 64)) gp (Z_to_bv 64 RATP_A) u5 u6 u7
                         (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72)) u10 u11 u12 u13 u14 u15 u16 u17
                         (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                         (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (ds_status ds)) s7
                         s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (Z_to_bv 64 A_DE_RA_ST) fc None m' (seg_rom psegs)
           /\ munch [(sp - 64, sp)] m m1 /\ wmono psegs m m1 /\ adeA_frame sp m1 ra s0 s1 s2 s3 s4 s5 s6
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegs m' /\ stk psegs m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 (ab3_addr kS + 32))] /\ shz0 psegs m' pv 112)).
    - (* ===== the replay ===== *)
      eapply (ade_entryA AI RESV Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS + 32) opq (ds_status ds) iP kP
                [ZF iH; ZF iR; ZF iW; ZF iS]);
        [exact GEO| exact FP| exact HA| exact LR| exact BP| exact MI| exact ST| exact RT| exact LOA| exact LOS| exact STOP
        | exact PVL| exact FSTK| exact T1| exact (proj1 CELLS)| exact OPQ| exact (proj1 (proj2 CELLS))
        | exact (proj1 (proj2 (proj2 CELLS)))| exact SZP0| exact SZS0| exact STOK| ].
      intros RNG1 st1 m1 m2 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2.
      assert (CELLS1 : ade_cellsA m1 pv (ab3_addr kS + 32) opq (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32)
                         (ab3_addr kR + 32) (ab3_addr kW + 32))
        by (eapply ade_cells_munchA; [exact MU1| exact WM1| lia| lia| lia| lia| exact CELLS]).
      (* -- head *)
      assert (LR1 : lbl_relA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
      assert (ND1 : List.NoDup (map fst (blk_remove iP (d_blocks d)))) by (apply NoDup_blk_remove; exact NDB).
      assert (BH1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iH = Some kH)
        by (rewrite LibRepAP.bmapA_rem; [exact BH| exact NDB| exact DHP| exact LR]).
      assert (BR1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iR = Some kR)
        by (rewrite LibRepAP.bmapA_rem; [exact BR| exact NDB| exact DRP| exact LR]).
      assert (BW1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW| exact NDB| exact DWP| exact LR]).
      assert (BS1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| exact DSP| exact LR]).
      change A_DE_RA_PB with (AddrAU.f_deflateEnd + 0x160).  (* both: the call's ra is the join point itself *)
      eapply (ade_step2A AI RESV Lay RNG RNG1 _ st1 LO _ FK m1 m2 sp lo pv opq (ds_status ds)
                (AddrAU.f_deflateEnd + 0x160) 120 (AddrAU.f_deflateEnd + 0x1b8) iH iS kH bz kS
                [ZF iR; ZF iW; ZF iS] (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32) (ab3_addr kW + 32));
        [unfold ade_tab; left; reflexivity| exact GEO| exact FP| exact LE1| exact HA2
        | rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BH1| rewrite d_blocks_sdA; exact BS1
        | exact MI2| exact ST2| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T2
        | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP2| exact CELLS1| exact (proj2 (proj2 (proj2 (proj2 (proj2 CELLS1)))))| ].
      intros RNG2 st2 m3 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- prev *)
      assert (LR2 : lbl_relA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))
        by (apply lbl_relA_remove; exact LR1).
      assert (ND2 : List.NoDup (map fst (blk_remove iH (blk_remove iP (d_blocks d))))) by (apply NoDup_blk_remove; exact ND1).
      assert (BR2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iR = Some kR)
        by (rewrite LibRepAP.bmapA_rem; [exact BR1| exact ND1| exact DRH| exact LR1]).
      assert (BW2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW1| exact ND1| exact DWH| exact LR1]).
      assert (BS2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS1| exact ND1| exact DSH| exact LR1]).
      (* both: the step ends at the next join point itself (+ 0x1b8) *)
      eapply (ade_step2A AI RESV Lay RNG RNG2 _ st2 LO _ FK m1 m3 sp lo pv opq (ds_status ds)
                (AddrAU.f_deflateEnd + 0x1b8) 112 (AddrAU.f_deflateEnd + 0x210) iR iS kR bz kS
                [ZF iW; ZF iS] (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32) (ab3_addr kW + 32));
        [unfold ade_tab; right; left; reflexivity| exact GEO| exact FP| exact LE2| exact HA3
        | rewrite d_blocks_sdA; exact LR2| rewrite d_blocks_sdA; exact BR2| rewrite d_blocks_sdA; exact BS2
        | exact MI3| exact ST3| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T3
        | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP3| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 (proj2 CELLS1)))))| ].
      intros RNG3 st3 m4 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 LE3 HA4 SO4 MI4 ST4 KP4.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- window *)
      assert (LR3 : lbl_relA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))))
        by (apply lbl_relA_remove; exact LR2).
      assert (ND3 : List.NoDup (map fst (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))))
        by (apply NoDup_blk_remove; exact ND2).
      assert (BW3 : bmapA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW2| exact ND2| exact DWR| exact LR2]).
      assert (BS3 : bmapA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS2| exact ND2| exact DSR| exact LR2]).
      (* both: the step ends at the next join point itself (+ 0x210) *)
      eapply (ade_step2A AI RESV Lay RNG RNG3 _ st3 LO _ FK m1 m4 sp lo pv opq (ds_status ds)
                (AddrAU.f_deflateEnd + 0x210) 96 (AddrAU.f_deflateEnd + 0x268) iW iS kW bz kS
                [ZF iS] (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32) (ab3_addr kW + 32));
        [unfold ade_tab; right; right; left; reflexivity| exact GEO| exact FP| exact LE3| exact HA4
        | rewrite d_blocks_sdA; exact LR3| rewrite d_blocks_sdA; exact BW3| rewrite d_blocks_sdA; exact BS3
        | exact MI4| exact ST4| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T4
        | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP4| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 CELLS1))))| ].
      intros RNG4 st4 m5 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 LE4 HA5 SO5 MI5 ST5 KP5.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- the state *)
      assert (LR4 : lbl_relA (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                      (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                         (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                            (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))))
        by (apply lbl_relA_remove; exact LR3).
      assert (BS4 : bmapA (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                      (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                         (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                            (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS3| exact ND3| exact DSW| exact LR3]).
      pose proof (LibRepAP.bmapA_In _ _ _ _ BS4) as INS4.
      lazymatch type of INS4 with In _ ?L4 => pose proof (In_LO_heapA LO L4 FK bz INZ) as IZ4 end.
      pose proof (In_LBL_heapA LO _ FK kS INS4) as IS4.
      pose proof (ade_cells_presA AI _ _ _ _ bz kS _ _ _ _ _ _ _ KP5 IZ4 IS4 BZ0 Z1 Z2 KS0 SSZ KST BZT CELLS1) as CELLS5.
      pose proof (shz_pvA _ _ _ _ _ bz pv HA5 IZ4 Z1 Z2 Z8) as SZP5.
      change (AddrAU.f_deflateEnd + 0x268) with A_DE_L4.  (* both: the last step ends at L4 itself *)
      (* release path: the footprint at RNG4 from the heap there (the z_stream and the state still listed) *)
      pose proof (adeA_fp_fpkA AI Lay RNG RNG4 (psa_m st4) LO _ FK m5 bz kS sp lo pv LE4 HA5 INZ INS4 Z1 Z2 Z8 SSZ LOA LOS
                    SP16 STOP FSTK (proj1 FP)) as FP4.
      eapply (ade_stA AI RESV Lay RNG4 _ st4 LO _ FK m5 sp lo pv (ab3_addr kS + 32) opq (ds_status ds) iS kS);
        [exact GEO| exact FP4| exact HA5| rewrite d_blocks_sdA; exact LR4
        | rewrite d_blocks_sdA; exact BS4| reflexivity| exact MI5| exact ST5| exact LOA| exact LOS| exact STOP| exact PVL
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE4| exact FSTK|];
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
        | exact T5| exact (proj1 CELLS5)| exact OPQ| exact SZP5| ].
      intros RNG5 st5 m6 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE5 HA6 SO6 MI6 ST6 KP6.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
      pose proof (apres_stepA AI LO iS _ _ FK (sp - 64) m1 m5 m6 KP5 KP6) as KPF.
      pose proof (In_LO_heapA LO
                    (lremA iS (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                       (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                          (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                             (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))))) FK bz INZ) as IZ6.
      cbn [snd]. rewrite bremsA_five, lremsA_five.
      split; [reflexivity|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE4 LE5)|].
      exists m1, m6, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity|].
      split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
      split; [exact HA6|].
      split; [rewrite SO6, SO5, SO4, SO3, SO2; reflexivity|].
      split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA6 RT)|].
      split; [exact KPF|].
      split.
      { apply (rw_cells_hdA _ _ _ _ [C8 (Z_to_bv 64 A_FA_ZALLOC); C8 (Z_to_bv 64 A_FA_ZFREE); C8 (Z_to_bv 64 opq)]).
        pose proof (proj1 CELLS1) as ZS1. unfold ade_strm in ZS1.
        eapply (rw_cells_pres_blkA AI); [exact KPF| exact ZS1| exact IZ6| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
      exact (shz_pvA _ _ _ _ _ bz pv HA6 IZ6 Z1 Z2 Z8).
    - (* ===== the tick's write-back and the return ===== *)
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      assert (FR5 : adeA_frame sp m5 ra s0 s1 s2 s3 s4 s5 s6).
      { unfold adeA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      pose proof (In_LO_heapA LO (lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) FK bz INZ) as IZ5.
      pose proof GEO as (_ & _ & _ & SPL & _).
      (* release path: the state is freed; adeA_fpz from the z_stream's block at RNG5 *)
      eapply A_de2F.adeA_ret_ok; [exact GEO| exact (adeA_fpz_fpkA AI _ _ _ _ _ m5 bz sp pv _ LE5 HA5 IZ5 Z1 Z2 Z8 SPL FP)
                                 | exact ST5| exact MI5| exact RT5| exact FR5| exact ZC5| exact SZ5| exact STOK| ].
      intros m6 b1 MU6 WM6 MI6 RT6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists (to_ablock bz). split; [exact IZ5|].
        cbn; unfold ab3_addr, ab3_size in *; lia. }
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|]. split; [exact RT6|]. split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 64) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (aclient_lt_atopA _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside].
        (*                speed, proof only: the goal ~ (sp - 64 <= a < sp) from AL, LOA, LOS only (a Show      , round
           cz8; the whole-context lia took 6.6 s u) *)
        split; [first [ solve [ clear - AL LOA LOS; lia ] | lia ]| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.
End Walk.
