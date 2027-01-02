(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ArmKeepKitSAU A_zsiteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibeStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibeF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibewStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1W.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA7S.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).
Lemma ibe_runA : forall (req garb : Z -> Z -> Z) (ist : inflate_state) (z : zstrm) (g : zghost),
  InfBack.inflateBackEnd_m (hooksD req garb) ist z g
  = Prog.MRet ((z, Z_OK), mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF (is_self_blk ist) :: zg_log g)).
Proof. intros req garb ist z g. reflexivity. Qed.
Lemma shadow_byte_ofA : forall P n x, 0 <= P -> P mod 8 = 0 ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P n) -> 0 < n ->
  P <= 8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) < P + n
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)) = x.
Proof.
  intros P n x HP H8 Hx Hn. split; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.shad_unshad].
  unfold shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *.
  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.
Section IbewA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).
  Theorem inflateBackEnd_A : A_ibewStmt.inflateBackEnd_stmtA AI RESV.
  Proof.
    unfold A_ibewStmt.inflateBackEnd_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc lo pv S j1 j2 ist z
           HP RV LR GR MI RT ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0 U2 ZS PV8 PV0 SHZ AMR PVI PVA FKL
           FSTK FSTKS FIMG FIMGS FPV FPVS.
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    unfold InflateBackStmtA.ZSTRM_SIZE_BA in *.
    unfold amem_rng, HIGHMEM_LO, SHB in AMR. unfold HIGHMEM_LO in LOH.
    set (b := is_self_blk ist) in *.
    destruct GR as (blk & BM & ES & EN).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FK)) by exact (In_LBL_heapA LB LBL FK blk INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HP INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    assert (ESb : S = ab3_addr blk + HOOK_HDR_A) by (rewrite ES; reflexivity).
    clear ES. subst S.
    destruct FKL as (cF & AF & kF & INF & F1 & F2).
    assert (INF' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cF) AF kF) (map to_ablock (LB ++ LBL) ++ FK))
      by (apply in_or_app; right; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB1 & FB2 & FB3).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FB1, FB2, FB3.
    assert (PVL : pv + 112 <= lo) by lia.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (GEO : A_ibeStmt.abeA_geo spZ lo pv).
    { unfold A_ibeStmt.abeA_geo, amem_rng, HIGHMEM_LO, SHB. lia. }
    assert (FP : forall RNG' st' LB' m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' ->
                 AHEAPa L RNG' st' LB' m' ->
                 In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cF) AF kF) LB' ->
                 A_ibeStmt.abeA_fp RNG' spZ pv).
    { intros RNG' st' LB' m' LE HA' IN'. unfold A_ibeStmt.abeA_fp.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA') as SCF.
      destruct (blk_rng_fpkA AI L RNG RNG' st' LB' m' _ pv 112 14 LE SCF HA' IN'
                  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)
                  ltac:(cbn; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; lia)
                  FPV ltac:(rewrite <- NZP; exact FPVS))
        as (R3 & R4).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE| exact FIMG|];
              apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia|].
      assert (FSTK' : rng RNG' lo (al_top L - lo)).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
      split; [eapply rng_sub; [exact FSTK'| lia| lia]|].
      split; [exact R3| exact R4]. }
    unfold InflateBackStmtA.zstrm_back_cellsA in ZS.
    pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegsAUS m pv [CB 56 j1] _) ZS)) as ZS56.
    replace (pv + Z.of_nat (cells_size [CB 56 j1])) with (pv + 56) in ZS56 by (cbn; lia).
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS m (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))] _) ZS56))
      as CS.
    pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegsAUS m (pv + 56)
                                [C8 (wz (ab3_addr blk + HOOK_HDR_A)); C8 (wz AddrAUS.f_fa_zalloc_hook)] _) ZS56)) as ZS72.
    replace (pv + 56 + Z.of_nat (cells_size [C8 (wz (ab3_addr blk + HOOK_HDR_A)); C8 (wz AddrAUS.f_fa_zalloc_hook)]))
      with (pv + 72) in ZS72 by (cbn; lia).
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS m (pv + 72) [C8 (wz AddrAUS.f_fa_zfree_hook); C8 (wz 0)] _) ZS72))
      as CW.
    unfold zliftD. apply A_zsiteSAU.implMDA_getD. cbv beta.
    rewrite ibe_runA. cbn [zg_log zg_tick zg_sched32 zg_cfg rev app].
    eapply (ZLiftSplitA.implMDA_bindD_fwdA RNG (replay [ZF b]) _ d s
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (blk_remove b (d_blocks d))
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' /\
         exists (m1 m' : mem) (jk : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_ibeStmt.A_IBE_RA) (wz (spZ - 32)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56))
                         (wz (shadow_of (pv + 56))) u10 u11 u12 u13 u14 u15 u16 u17
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_ibeStmt.A_IBE_RA) fc None m' (seg_rom psegsAUS)
           /\ munch [(spZ - 32, spZ)] m m1 /\ wmono psegsAUS m m1
           /\ AHEAPa L RNG' (psa_m st') (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so s /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (spZ - 32) /\ rt_cellsA m'
           /\ apres (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) (spZ - 32) m1 m'
           /\ A_ibeStmt.abeA_frame spZ m' jk ra s0 s1
           /\ rw_cells psegsAUS m' (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))] /\ shz0 psegsAUS m' pv 112
           /\ stk_shz0 psegsAUS m' spZ A_ibewStmt.IBEW_STACK_A)).
    -
      apply A_zallocA.implMDA_prefix.
      eapply A_ibeF.abeA_enter_ok;
        [ exact GEO| exact (FP RNG (psa_m s) _ m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ _) HP INF')
        | exact ST| exact MI| exact RT| exact CS| exact CW| exact SHZ
        | unfold HOOK_HDR_A; lia| lia| reflexivity| lia| ].
      intros m1 jk a2' a4' a5' MU1 WM1 MI1 RT1 ST1 FR1 CS1 CW1 SHZ1.
      apply evtF_done.
      assert (HA1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
        constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
      change (wz AddrAUS.f_fa_zfree_hook) with (wz A_FA_ZFREE).
      eapply (ZdEndA1W.ade_hfreeA AI RESV L RNG d s LB LBL FK m1);
        [ exact HA1| exact LR| exact BM| exact MI1| exact ST1| lia
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; lia
        | Z.div_mod_to_equations; lia| lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia); exact U2
        |
          left; rewrite !unsigned_lit by lia; lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia); unfold A_ibeStmt.A_IBE_RA; lia
        | rewrite unsigned_lit by (unfold A_ibeStmt.A_IBE_RA; lia);
            unfold A_ibeStmt.A_IBE_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; lia
        | exact FSTK| ].
      intros RNG' st' m' t0' t1' t2' a0' a1' a2'' a3' a4'' a5'' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
      rewrite ret_pc_even by (vm_compute; intuition congruence).
      cbn [ZHooksD.replayD]. apply A_zsiteSAU.implMDA_retD. apply evtF_done.
      assert (KPx : forall x, 0 <= x < 2^64 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI
                  (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) (spZ - 32) x ->
                m' (Mem.wa x) = m1 (Mem.wa x)) by (intros x Hx HC; exact (proj1 (KP x Hx HC))).
      assert (INF2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cF) AF kF)
                       (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK))
        by (apply in_or_app; right; exact INF).
      assert (FR' : A_ibeStmt.abeA_frame spZ m' jk ra s0 s1).
      { unfold A_ibeStmt.abeA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP| exact FR1| lia| lia| cbn; lia]. }
      assert (CS' : rw_cells psegsAUS m' (pv + 56) [C8 (wz (ab3_addr blk + HOOK_HDR_A))]).
      { eapply (rw_cells_pres_blkA AI); [exact KP| exact CS1| exact INF2| cbn; lia| cbn; lia| lia| cbn; lia]. }
      assert (SHZ' : shz0 psegsAUS m' pv 112).
      { unfold shz0, u8ro in SHZ1 |- *. eapply LibRepAP.bytes_at_agreeL; [exact SHZ1|]. intros x Hx.
        rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA pv 112 x ltac:(lia) PV8 Hx ltac:(lia)) as (XR & XE).
        apply KPx; [clear - XR F2 FB3 AHI PV0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in XR; lia|].
        right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
        split; [right; right; exists cF, AF, kF; split; [exact INF2| lia]| symmetry; exact XE]. }
      assert (SZ' : stk_shz0 psegsAUS m' spZ A_ibewStmt.IBEW_STACK_A).
      { unfold stk_shz0, shz0, u8ro, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in SZ |- *.
        eapply LibRepAP.bytes_at_agreeL; [exact SZ|]. intros x Hx. rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA (spZ - (32 + 8192)) (32 + 8192) x ltac:(lia) ltac:(Z.div_mod_to_equations; lia) Hx
                    ltac:(lia)) as (XR & XE).
        assert (XB : 2147450880 <= x < 2 ^ 44 + 2147450880)
          by (clear - XR LOS LOA ALO AHI TOP47 SPT; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in XR; lia).
        rewrite (KPx x ltac:(lia)).
        - apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
        - right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
          split; [left; lia| symmetry; exact XE]. }
      cbn [snd]. split; [reflexivity|]. split; [exact LE|].
      exists m1, m', jk, t0', t1', t2', a0', a1', a2'', a3', a4'', a5'', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity|].
      split; [exact MU1|]. split; [exact WM1|]. split; [exact HA'|]. split; [exact SOE|]. split; [exact MI'|].
      split; [exact ST'|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA' RT)|].
      split; [exact KP|]. split; [exact FR'|]. split; [exact CS'|]. split; [exact SHZ'| exact SZ'].
    -
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & jk & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & FR5 & CS5 & SHZ5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zsiteSAU.implMDA_modify_ret.
      eapply A_ibeF.abeA_zf_ok; [exact GEO| exact (FP RNG5 (psa_m st5) _ m5 LE5 HA5 (in_or_app _ _ _ (or_intror INF)))
                                | exact ST5| exact MI5| exact FR5| exact CS5| exact SHZ5| ].
      intros m6 MU6 WM6 MI6 ST6 ZS6 SZ6.
      assert (HA6 : AHEAPa L RNG5 (psa_m st5) (map to_ablock (LB ++ lremA b (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left.
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cF) AF kF).
        split; [apply in_or_app; right; exact INF| cbn; lia]. }
      unfold A_ibewStmt.ibew_postA. cbv beta iota.
      rewrite !unsigned_lit by lia.
      split; [exact LE5|].
      exists u5, u6, u7, u11, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, FR, fc, m6.
      split; [reflexivity|].
      split; [exact FRM0|]. split; [reflexivity|].
      split; [cbn [snd]; apply ZdEndA1S.sd_alloc_n_selfAS|].
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ST6|].
      split.
      {
        unfold stk_shz0, shz0, u8ro, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK
          in SZ5 |- *.
        eapply LibRepAP.bytes_at_agreeL; [exact SZ5|]. intros x Hx. rewrite repeat_length in Hx.
        destruct (shadow_byte_ofA (spZ - (32 + 8192)) (32 + 8192) x ltac:(lia) ltac:(Z.div_mod_to_equations; lia) Hx
                    ltac:(lia)) as (XR & _).
        assert (XB : 2147450880 <= x < 2 ^ 44 + 2147450880)
          by (clear - XR LOS LOA ALO AHI TOP47 SPT; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in XR; lia).
        apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split.
      {
        intros a Ha HC NX.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (spZ - 32) spZ m1 m5 KP5
                      ltac:(lia) (fun b0 Hb => Hb)) as KP5'.
        destruct (KP5' a Ha HC) as [E5 W5].
        pose proof (ZdEndA7S.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
        assert (E1 : m1 (wa a) = m (wa a)).
        { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        assert (E6 : m6 (wa a) = m5 (wa a)).
        { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        split; [rewrite E6, E5, E1; reflexivity|].
        intros W0. apply WM6. apply W5. apply WM1. exact W0. }
      split; [exact ZS6| exact SZ6].
  Qed.
End IbewA.
