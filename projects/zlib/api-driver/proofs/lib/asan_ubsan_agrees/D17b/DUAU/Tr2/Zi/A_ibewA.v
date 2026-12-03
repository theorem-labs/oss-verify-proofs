(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* s5 (                ), seat of the Both/ layer,             the both twin of                  (template md5
   c883c181), made by                             the template's lines with the Require lines and the
   whole paths pointed at the Both texts, and the image's addresses re-written from the laid names:
   none.
   No head is re-stated in words. The template's header follows. *)
(*        (arm 24 on ASan, (c) of           item 4; r0 PROOF           ): THE PROOF of A_ibewStmt.inflateBackEnd_stmtA,
   inflateBackEnd on the set-17 dsl ASan image as ONE call of the model, in ZiEndA3's shape for inflateEnd:
   - the model's head: inflateBackEnd_m logs its one free (ibe_runA), so zliftD is the replay of [ZF b], the tick's
     write-back (unchanged) and the return of (z, Z_OK);
   - the replay: pc-inflate's A_ibeF.abeA_enter_ok (the prologue and the checks), then             's generic free
     through the zfree hook (ZdEndA1.ade_hfreeA; the unwinder stops at once, s0 = st + 56 lies in a fake frame);
   - the return: A_ibeF.abeA_zf_ok (strm->state := NULL, the epilogue);
   - the post: the heap list loses the state's block (ade_hfreeA's list shape is the statement's), the frame rule
     from the three steps (two munches and the hook's aheap_pres), the stack window's and st's zero shadow carried
     the same way.
   Release path (          ,               ): the free gives AFpZone.fpk; st's footprint after it comes from its fake
   frame (ZdEndA2.blk_rng_fpkA, with AMalloc_iface.AI_fakez: the fake region clear of the shadow gap). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibeStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibeF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibewStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA1W.   (* BOTH: ade_hfreeA is in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA7.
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

(** inflateBackEnd's model on the hooks of zliftD: the one free logged, the tick untouched *)
Lemma ibe_runA : forall (req garb : Z -> Z -> Z) (ist : inflate_state) (z : zstrm) (g : zghost),
  InfBack.inflateBackEnd_m (hooksD req garb) ist z g
  = Prog.MRet ((z, Z_OK), mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF (is_self_blk ist) :: zg_log g)).
Proof. intros req garb ist z g. reflexivity. Qed.

(** a shadow byte of an application range is the shadow of a byte of it *)
Lemma shadow_byte_ofA : forall P n x, 0 <= P -> P mod 8 = 0 ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P n) -> 0 < n ->
  P <= 8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < P + n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)) = x.
Proof.
  intros P n x HP H8 Hx Hn. split; [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
  unfold shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section IbewA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  Theorem inflateBackEnd_A : A_ibewStmt.inflateBackEnd_stmtA AI RESV.
  Proof.
    unfold A_ibewStmt.inflateBackEnd_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc lo pv S j1 j2 ist z
           HP RV LR GR MI RT ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0 U2 ZS PV8 PV0 SHZ AMR PVI PVA FKL
           FSTK FSTKS FIMG FIMGS FPV FPVS.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    unfold ZiBackStmtA.ZSTRM_SIZE_BA in *.
    unfold amem_rng, HIGHMEM_LO, SHB in AMR. unfold HIGHMEM_LO in LOH.
    (* the state's block: the table's entry for b, its grant S *)
    set (b := is_self_blk ist) in *.
    destruct GR as (blk & BM & ES & EN).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FK)) by exact (In_LBL_heapA LB LBL FK blk INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HP INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (ESb : S = ab3_addr blk + HOOK_HDR_A) by (rewrite ES; reflexivity).
    clear ES. subst S.
    (* st lies in a fake frame of FK, so below ATOP and apart from the stack *)
    destruct FKL as (cF & AF & kF & INF & F1 & F2).
    assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cF) AF kF) (map to_ablock (LB ++ LBL) ++ FK))
      by (apply in_or_app; right; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB1 & FB2 & FB3).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB1, FB2, FB3.
    assert (PVL : pv + 112 <= lo) by lia.
    (* the footprint and the geometry of A_ibeStmt *)
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (GEO : A_ibeStmt.abeA_geo spZ lo pv).
    { unfold A_ibeStmt.abeA_geo, amem_rng, HIGHMEM_LO, SHB. lia. }
    (* release path: the footprint at any later heap that lists st's fake frame, across the free's fpk: the image and
       the stack by numbers, st and its shadow zone-apart (ZdEndA2.blk_rng_fpkA's fake case) *)
    assert (FP : forall RNG' st' LB' m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
                 AHEAPa L RNG' st' LB' m' ->
                 In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cF) AF kF) LB' ->
                 A_ibeStmt.abeA_fp RNG' spZ pv).
    { intros RNG' st' LB' m' LE HA' IN'. unfold A_ibeStmt.abeA_fp.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA') as SCF.
      destruct (blk_rng_fpkA AI L RNG RNG' st' LB' m' _ pv 112 14 LE SCF HA' IN'
                  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)
                  ltac:(cbn; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; lia)
                  FPV ltac:(rewrite <- NZP; exact FPVS))
        as (R3 & R4).
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FIMG|];
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia|].
      assert (FSTK' : rng RNG' lo (al_top L - lo)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop. lia. }
      split; [eapply rng_sub; [exact FSTK'| lia| lia]|].
      split; [exact R3| exact R4]. }
    (* the z_stream's fields *)
    unfold ZiBackStmtA.zstrm_back_cellsA in ZS.
    pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegs m pv [CB 56 j1] _) ZS)) as ZS56.
    replace (pv + Z.of_nat (cells_size [CB 56 j1])) with (pv + 56) in ZS56 by (cbn; lia).
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))] _) ZS56))
      as CS.
    pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegs m (pv + 56)
                                [C8 (wz (ab3_addr blk + HOOK_HDR_A)); C8 (wz AddrAU.f_fa_zalloc_hook)] _) ZS56)) as ZS72.
    replace (pv + 56 + Z.of_nat (cells_size [C8 (wz (ab3_addr blk + HOOK_HDR_A)); C8 (wz AddrAU.f_fa_zalloc_hook)]))
      with (pv + 72) in ZS72 by (cbn; lia).
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m (pv + 72) [C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0)] _) ZS72))
      as CW.
    (* the model's head: the one free logged, the replay, the tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite ibe_runA. cbn [zg_log zg_tick zg_sched32 zg_cfg rev app].
    eapply (A_hookF.implMDA_bindD RNG (replay [ZF b]) _ d s
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (blk_remove b (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path *)
         exists (m1 m' : mem) (jk : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_ibeStmt.A_IBE_RA) (wz (spZ - 32)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56))
                         (wz (shadow_of (pv + 56))) u10 u11 u12 u13 u14 u15 u16 u17
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_ibeStmt.A_IBE_RA) fc None m' (seg_rom psegs)
           /\ munch [(spZ - 32, spZ)] m m1 /\ wmono psegs m m1
           /\ AHEAPa L RNG' (psa_m st') (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so s /\ mem_inv psegs m' /\ stk psegs m' lo (spZ - 32) /\ rt_cellsA m'
           /\ apres (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) (spZ - 32) m1 m'
           /\ A_ibeStmt.abeA_frame spZ m' jk ra s0 s1
           /\ rw_cells psegs m' (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))] /\ shz0 psegs m' pv 112
           /\ stk_shz0 psegs m' spZ A_ibewStmt.IBEW_STACK_A)).
    - (* ===== the replay: the prologue, then the state's free ===== *)
      apply A_zallocA.implMDA_prefix.
      eapply A_ibeF.abeA_enter_ok;
        [ exact GEO| exact (FP RNG (psa_m s) _ m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ _) HP INF')
        | exact ST| exact MI| exact RT| exact CS| exact CW| exact SHZ
        | unfold HOOK_HDR_A; lia| lia| reflexivity| lia| ].
      intros m1 jk a2' a4' a5' MU1 WM1 MI1 RT1 ST1 FR1 CS1 CW1 SHZ1.
      apply evtF_done.
      assert (HA1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
        constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
      change (wz AddrAU.f_fa_zfree_hook) with (wz A_FA_ZFREE).
      (* BOTH: the walk result lives in the W text (ZdEndA1W); s0 = strm + 56 at this hook call in both images *)
      eapply (ZdEndA1W.ade_hfreeA AI RESV L RNG d s LB LBL FK m1);
        [ exact HA1| exact LR| exact BM| exact MI1| exact ST1| lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
        | Z.div_mod_to_equations; lia| lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia); exact U2
        | (* BOTH: ade_hfreeA's frame-pointer premise is a disjunction (seat B's edition of ZdEndA1W): here s0 <= sp *)
          left; rewrite !unsigned_lit by lia; lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia); unfold A_ibeStmt.A_IBE_RA; lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia);
            unfold A_ibeStmt.A_IBE_RA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; lia
        | exact FSTK| ].
      intros RNG' st' m' t0' t1' t2' a0' a1' a2'' a3' a4'' a5'' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
      rewrite ret_pc_even by (unfold A_ibeStmt.A_IBE_RA; lia).
      cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
      (* what the hook keeps: the frame (stack at or above its sp), st's fields (in its fake frame), the shadows *)
      assert (KPx : forall x, 0 <= x < 2^64 ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                  (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) (spZ - 32) x ->
                m' (Mem.wa x) = m1 (Mem.wa x)) by (intros x Hx HC; exact (proj1 (KP x Hx HC))).
      assert (INF2 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cF) AF kF)
                       (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK))
        by (apply in_or_app; right; exact INF).
      assert (FR' : A_ibeStmt.abeA_frame spZ m' jk ra s0 s1).
      { unfold A_ibeStmt.abeA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP| exact FR1| lia| lia| cbn; lia]. }
      assert (CS' : rw_cells psegs m' (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))]).
      { eapply (rw_cells_pres_blkA AI); [exact KP| exact CS1| exact INF2| cbn; lia| cbn; lia| lia| cbn; lia]. }
      assert (SHZ' : shz0 psegs m' pv 112).
      { unfold shz0, u8ro in SHZ1 |- *. eapply LibRepAP.bytes_at_agreeL; [exact SHZ1|]. intros x Hx.
        rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA pv 112 x ltac:(lia) PV8 Hx ltac:(lia)) as (XR & XE).
        apply KPx; [clear - XR F2 FB3 AHI PV0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in XR; lia|].
        right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [right; right; exists cF, AF, kF; split; [exact INF2| lia]| symmetry; exact XE]. }
      assert (SZ' : stk_shz0 psegs m' spZ A_ibewStmt.IBEW_STACK_A).
      { unfold stk_shz0, shz0, u8ro, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in SZ |- *.
        eapply LibRepAP.bytes_at_agreeL; [exact SZ|]. intros x Hx. rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA (spZ - (32 + 8192)) (32 + 8192) x ltac:(lia) ltac:(Z.div_mod_to_equations; lia) Hx
                    ltac:(lia)) as (XR & XE).
        assert (XB : 2147450880 <= x < 2 ^ 44 + 2147450880)
          by (clear - XR LOS LOA ALO AHI TOP47 SPT; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in XR; lia).
        rewrite (KPx x ltac:(lia)).
        - apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
        - right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
          split; [left; lia| symmetry; exact XE]. }
      cbn [snd]. split; [reflexivity|]. split; [exact LE|].
      exists m1, m', jk, t0', t1', t2', a0', a1', a2'', a3', a4'', a5'', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity|].
      split; [exact MU1|]. split; [exact WM1|]. split; [exact HA'|]. split; [exact SOE|]. split; [exact MI'|].
      split; [exact ST'|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA' RT)|].
      split; [exact KP|]. split; [exact FR'|]. split; [exact CS'|]. split; [exact SHZ'| exact SZ'].
    - (* ===== the tick's write-back, the return, the post ===== *)
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & jk & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & FR5 & CS5 & SHZ5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      eapply A_ibeF.abeA_zf_ok; [exact GEO| exact (FP RNG5 (psa_m st5) _ m5 LE5 HA5 (in_or_app _ _ _ (or_intror INF)))
                                | exact ST5| exact MI5| exact FR5| exact CS5| exact SHZ5| ].
      intros m6 MU6 WM6 MI6 ST6 ZS6 SZ6.
      assert (HA6 : AHEAPa L RNG5 (psa_m st5) (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left.
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cF) AF kF).
        split; [apply in_or_app; right; exact INF| cbn; lia]. }
      unfold A_ibewStmt.ibew_postA. cbv beta iota.
      rewrite !unsigned_lit by lia.
      split; [exact LE5|].
      exists u5, u6, u7, u11, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, FR, fc, m6.
      split; [reflexivity|].
      split; [exact FRM0|]. split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ST6|].
      split.
      { (* the stack window's zero shadow: the return's write is st's state field, not a shadow byte *)
        unfold stk_shz0, shz0, u8ro, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK
          in SZ5 |- *.
        eapply LibRepAP.bytes_at_agreeL; [exact SZ5|]. intros x Hx. rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA (spZ - (32 + 8192)) (32 + 8192) x ltac:(lia) ltac:(Z.div_mod_to_equations; lia) Hx
                    ltac:(lia)) as (XR & _).
        assert (XB : 2147450880 <= x < 2 ^ 44 + 2147450880)
          by (clear - XR LOS LOA ALO AHI TOP47 SPT; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in XR; lia).
        apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split.
      { (* the frame rule *)
        intros a Ha HC NX.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (spZ - 32) spZ m1 m5 KP5
                      ltac:(lia) (fun b0 Hb => Hb)) as KP5'.
        destruct (KP5' a Ha HC) as [E5 W5].
        pose proof (ZdEndA7.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
        assert (E1 : m1 (wa a) = m (wa a)).
        { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        assert (E6 : m6 (wa a) = m5 (wa a)).
        { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        split; [rewrite E6, E5, E1; reflexivity|].
        intros W0. apply WM6. apply W5. apply WM1. exact W0. }
      split; [exact ZS6| exact SZ6].
  Qed.
End IbewA.
