(*                      (              writer;                    /        /       ; TOP PATH: I3's FS_KI -> ASpMachI3's KI_I): D17b/DUAU/Tr2/Zi/ZiEndA3.v =
   11-15 BOTH ROUTE (                         ; the relabel of the DUA r2 text wrote the ASan frame form aieA_frame .. x22, against the placed AU              's `CB 8 jk` form): port_r4 +             + retarget_r5 +             (                  bundle) of the unreplayed Both text                                                                  md5                                  (replay guard:   , 5 patterns). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                    ): inflateEnd EQUAL up to addresses (536 bytes, 134 instructions; the 1 differing instruction reads the .got slot of __asan_shadow_memory_dynamic_address on both), fa_zfree_hook EQUAL; fa_zalloc_hook differs but is not walked here. The stream's zalloc / zfree VALUES: the AU new_stream stores fa_zalloc_hook+0 (new_stream+0x48..+0x5c) and fa_zfree_hook+0 (new_stream+0x74..+0x84), each gated by the fa_ready byte, i.e. AddrAU.f_fa_zalloc_hook / AddrAU.f_fa_zfree_hook. Literal scans (                    against the 11-15 Both AddrA): no complement, no LAYOUT literal. retarget_r5: no FIXED / REVIEW line. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate (ASan inflate, inflateEnd's kill, part 3,           ): THE PROOF of ZiEndA1.iend_walkA, layer 1 of the
   kill, in             's shape for deflateEnd (DUA/Zd/ZdEndA7.dend_walkA_ok): the model's head (inflateEnd_m logs the
   frees), the replay split from the tick's write-back (implMDA_bindD), the replay walked by ZiEndA2's stages (with a
   window: aie_winA then aie_stA; without: A_iendF.aieA_enter0 then aie_stA), then the return (A_iendF.aieA_zfs:
   strm->state = NULL and the epilogue). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iendF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).

(** the frees' bookkeeping, one or two ids *)
Lemma bremsA_two : forall i1 i2 (bl : list (N * (aptrA * Z))), bremsA [i1; i2] bl = blk_remove i2 (blk_remove i1 bl).
Proof. intros. cbn [bremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.
Lemma lremsA_two : forall i1 i2 (bl : list (N * (aptrA * Z))) LBL,
  lremsA [i1; i2] bl LBL = lremA i2 (blk_remove i1 bl) (lremA i1 bl LBL).
Proof. intros. cbn [lremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.
Lemma bremsA_one : forall i1 (bl : list (N * (aptrA * Z))), bremsA [i1] bl = blk_remove i1 bl.
Proof. intros. cbn [bremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.
Lemma lremsA_one : forall i1 (bl : list (N * (aptrA * Z))) LBL, lremsA [i1] bl LBL = lremA i1 bl LBL.
Proof. intros. cbn [lremsA]. reflexivity. Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Theorem iend_walkA_ok : iend_walkA AI RESV.
  Proof.
    unfold iend_walkA.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ist z pv opq mode W bz kS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK FIMG TW TS INZ Z1 Z2 Z8 OPQ BS SSZ WIN ZS CS0 CW MR CHK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (aie_geo_fpA AI Lay RNG (psa_m st) LO LBL FK m bz kS sp lo pv HA INZ INS Z1 Z2 Z8 SSZ LOA LOS SP16 STOP FSTK
                FIMG) as (GEO & FP & PVL & BZ0 & BZT & KS0 & KST & KSL).
    pose proof GEO as (_ & _ & SPH & _ & PV0 & _).
    destruct (aie_shzA AI _ _ _ _ _ bz kS pv HA (In_LO_heapA LO LBL FK bz INZ) (In_LBL_heapA LO LBL FK kS INS) Z1 Z2 Z8 SSZ)
      as [SZP0 SZS0].
    (* the z_stream's block: its cells and its shadow at any later heap that lists it *)
    assert (ZPRES : forall (LB' : list ablock) SP (m0 m' : mem) A cs, apres LB' SP m0 m' -> rw_cells psegs m0 A cs ->
              In (to_ablock bz) LB' -> pv + 56 <= A -> A + Z.of_nat (cells_size cs) <= pv + 88 -> rw_cells psegs m' A cs).
    { intros LB' SP m0 m' A cs KP RC IN B1 B2. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2, BZ0, BZT.
      cbn [fst snd] in Z1, Z2, BZ0, BZT.
      eapply (rw_cells_pres_blkA AI); [exact KP| exact RC| exact IN| ..]; cbn; lia. }
    assert (ZSHZ : forall L' RNG' st' (LB' : list ablock) (m' : mem), AHEAPa L' RNG' st' LB' m' -> In (to_ablock bz) LB' ->
              shz0 psegs m' (pv + 56) 32).
    { intros L' RNG' st' LB' m' HA' IZ'.
      destruct (ablk3_factsA AI _ _ _ _ _ _ HA' IZ') as (BKz & BNz & BTz & BMz & _ & _ & SBz).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKz.
      eapply (shz0_of_ablockA m' (ab3_addr bz) (ab3_size bz)); [exact SBz| lia| lia| Z.div_mod_to_equations; lia
                                                              | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]. }
    (* the model's head: the frees logged, the replay, the tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (inflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_iend_freesA.
    eapply (A_hookF.implMDA_bindD RNG (replay (map ZF (ie_freesA ist))) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
         exists (m1 m' : mem) (jk : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56)) (wz (pv + 72))
                         u10 u11 u12 u13 u14 u15 u16 u17
                         (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) s6
                         s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_IE_RA_S) fc None m' (seg_rom psegs)
           /\ munch [(sp - 64, sp)] m m1 /\ wmono psegs m m1 /\ aieA_frame sp m1 jk ra s0 s1 s2 s3 s4 s5
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegs m' /\ stk psegs m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ rw_cells psegs m' (pv + 56) [C8 (wz (ab3_addr kS + 32))] /\ shz0 psegs m' (pv + 56) 32)).
    - (* ===== the replay ===== *)
      unfold ie_freesA. destruct (is_window_blk ist) as [iW|] eqn:EW; cbn [oblkA app map].
      + (* -- with a window: its free, then the state's *)
        destruct WIN as (kW & BW & EWa & DWS). subst W.
        assert (BS1 : bmapA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) (is_self_blk ist) = Some kS)
          by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| intros E; apply DWS; symmetry; exact E| exact LR]).
        eapply (aie_winA AI RESV Lay RNG d st LO LBL FK m sp lo pv opq mode iW kW bz kS [ZF (is_self_blk ist)]);
          [exact GEO| exact FP| exact HA| exact LR| exact BW| exact MI| exact ST| exact RT| exact LOA| exact LOS
          | exact STOP| exact PVL| exact FSTK| exact TW| exact INZ| exact Z1| exact Z2| exact Z8
          | exact (LibRepAP.bmapA_In _ _ _ _ BS1)| exact SSZ| exact ZS| exact OPQ
          | exact CS0| exact CW| exact SZP0| exact SZS0| exact MR| ].
        intros RNG1 st1 m1 m2 jk u5 u6 u7 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2.
        assert (LR1 : lbl_relA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
        eapply (aie_stA AI RESV Lay RNG1 (sd_blocks d (blk_remove iW (d_blocks d))) st1 LO (lremA iW (d_blocks d) LBL) FK
                  m2 sp lo pv opq (is_self_blk ist) kS);
          [exact HA2| rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BS1| exact MI2| exact ST2| exact LOA
          | exact LOS| exact SP16| exact STOP| exact PV0| exact PVL
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE1| exact FSTK|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
          | exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        assert (ZS1 : rw_cells psegs m1 (pv + 56) (aie_strm (ab3_addr kS + 32) AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook opq)).
        { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from fst snd cells_size csize aie_strm].
          repeat split; try exact I; lia. }
        pose proof (apres_stepA AI LO (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) FK (sp - 64)
                      m1 m2 m3 KP2 KP3) as KPF.
        assert (IZ3 : In (to_ablock bz) (map to_ablock (LO ++ lremA (is_self_blk ist) (blk_remove iW (d_blocks d))
                                                              (lremA iW (d_blocks d) LBL)) ++ FK))
          by exact (In_LO_heapA _ _ FK bz INZ).
        cbn [snd]. rewrite bremsA_two, lremsA_two.
        split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE1 LE2)|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [rewrite SO3, SO2; reflexivity|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KPF|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz opq)]).
          eapply ZPRES; [exact KPF| exact ZS1| exact IZ3| lia| cbn; lia]. }
        exact (ZSHZ _ _ _ _ _ HA3 IZ3).
      + (* -- without a window: the state's free only *)
        subst W.
        apply A_zallocA.implMDA_prefix.
        eapply A_iendF.aieA_enter0_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                       | exact SZP0| exact SZS0| lia| lia| reflexivity| exact OPQ| exact MR| ].
        intros m1 jk a3n MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
        apply evtF_done.
        assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
          constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
        eapply (aie_stA AI RESV Lay RNG d st LO LBL FK m1 sp lo pv opq (is_self_blk ist) kS);
          [exact HA1| exact LR| exact BS| exact MI1| exact ST1| exact LOA| exact LOS| exact SP16| exact STOP| exact PV0
          | exact PVL| exact FSTK| exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        assert (IZ3 : In (to_ablock bz) (map to_ablock (LO ++ lremA (is_self_blk ist) (d_blocks d) LBL) ++ FK))
          by exact (In_LO_heapA _ _ FK bz INZ).
        cbn [snd]. rewrite bremsA_one, lremsA_one.
        split; [reflexivity|].
        split; [exact LE2|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [exact SO3|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KP3|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz opq)]).
          eapply ZPRES; [exact KP3| exact ZS1| exact IZ3| lia| cbn; lia]. }
        exact (ZSHZ _ _ _ _ _ HA3 IZ3).
    - (* ===== the tick's write-back and the return ===== *)
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & jk & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      assert (FR5 : aieA_frame sp m5 jk ra s0 s1 s2 s3 s4 s5).
      { unfold aieA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      pose proof (In_LO_heapA LO (lremsA (ie_freesA ist) (d_blocks d) LBL) FK bz INZ) as IZ5.
      pose proof GEO as (_ & _ & _ & SPL & _).
      (* release path: the state is freed; aieA_fpz from the z_stream's block at RNG5 *)
      eapply A_iendF.aieA_zfs_ok; [exact GEO| exact (aieA_fpz_fpkA AI _ _ _ _ _ m5 bz sp pv _ LE5 HA5 IZ5 Z1 Z2 Z8 SPL FP)
                                  | exact ST5| exact MI5| exact FR5| exact ZC5| exact SZ5| ].
      intros m6 b1 MU6 WM6 MI6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      assert (HA6 : AHEAPa Lay RNG5 (psa_m st5) (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists (to_ablock bz). split; [exact IZ5|].
        cbn; unfold ab3_addr, ab3_size in *; lia. }
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 64) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (ZdEndA7.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.
End Walk.
