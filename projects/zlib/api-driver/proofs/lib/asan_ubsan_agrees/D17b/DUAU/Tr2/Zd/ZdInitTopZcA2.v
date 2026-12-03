                                                                                                                             
                                                                                                                                                                                                                       
                                                                                                                   
                        
                                                                                                                                                                                                                     
                                                                                                        
                                                                                             
                                                                                                        
                                                                                                                                                                                              
                                       
                                                                                              
                                                     
                                                               
                                              
                                                                                                                  
                                                                                                           
                                                                                                                 
                                                                              
                                                                                                            
                                                                                         
                                                                                                          
                                                                                                   
                                                                                                                       
                     
                                                                                                                   
                                                                                                                     
                                                                                                
                                                                                                                     
                                                                                                                                 
                                                                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcIInitKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidZcA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopZcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitPostZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diZcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

                                                                          
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

                                                                                                                    
                                                 
Lemma zc_split2Z : forall (m : mem) pv (j0 j1 : list byte),
  rw_cells psegs m pv (ZcHkStmtA.zc_strm0A j0 j1) ->
  rw_cells psegs m pv [CB 48 (ZiInitCellA.sl j0 0 48)]
  /\ rw_cells psegs m (pv + 48) (A_diStmt.adi_strm (A_i2wKitA.bv8 j0 48) (A_i2wKitA.bv8 j0 56) 0 0 0)
  /\ rw_cells psegs m (pv + 88) [CB 24 j1]
  /\ 0 <= A_i2wKitA.bv8 j0 48 < 2 ^ 64 /\ 0 <= A_i2wKitA.bv8 j0 56 < 2 ^ 64.
Proof.
  intros m pv j0 j1 H. unfold ZcHkStmtA.zc_strm0A in H.
  apply A_i2wKitA.unglueA in H. destruct H as [HJ0 H]. apply A_i2wKitA.unglueA in H. destruct H as [HZA H].
  apply A_i2wKitA.unglueA in H. destruct H as [HZF H]. apply A_i2wKitA.unglueA in H. destruct H as [HOP HJ1].
  cbn [csize] in HZA, HZF, HOP, HJ1.
  repeat match goal with
  | Hx : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in Hx
  end.
  assert (L0 : length j0 = 64%nat) by (destruct HJ0 as [[[W _] _] _]; exact W).
  rewrite <- L0 in HJ0.
  pose proof (A_i2wKitA.piece_cbA m pv j0 0 48 HJ0 ltac:(rewrite L0; lia)) as C0.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv j0 48 8 HJ0 ltac:(rewrite L0; lia))) as C48.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv j0 56 8 HJ0 ltac:(rewrite L0; lia))) as C56.
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in C0, C48, C56.
  split; [at_addr C0|].
  split.
  { unfold A_diStmt.adi_strm.
    eapply A_i2wKitA.glueA; [at_addr C48| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr C56| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr HZA| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr HZF| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    at_addr HOP. }
  split; [at_addr HJ1|].
  split; apply ZcIInitKitA.bv8_range; rewrite L0; lia.
Qed.

Lemma sd_alloc_n_self0Z : forall (d : DS), sd_alloc_n d (d_alloc_n d) = d.
Proof. intros []; reflexivity. Qed.

Section Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
                                                                      
  Hypothesis ACI_ERRNO : ZcHookA.zc_ci_errnoA AI.
                                                                                                                  
  Hypothesis ACI_RO : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
                                                                                                          
  Hypothesis HFKB : forall L RNG st LB (m : mem) c F n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

                                                                                                                   
  Lemma w1_keepZ : forall L RNG' st (LH LBc : list ablock) (m m' : mem) pv SP,
    AHEAPa L RNG' st LH m' -> amem_rng pv 112 ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LBc SP a ->
       ~ ZcHkStmtA.d2zX pv a ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    TreesApiF6a.trees_tab_shz m -> Ck6aStmt.ck_tabs_shz0 m ->
    TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'.
  Proof.
    intros L RNG' st LH LBc m m' pv SP HP PVR KP TT CK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP) as AC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP) as HR.
    destruct ACI_RO as (jv & IJ & J1 & J2).
                                             
    assert (AGR : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges [(AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)] a ->
                  m' (wa (shadow_of a)) = m (wa (shadow_of a))
                  /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)).
    { intros a (iv & [<-|[]] & A1). cbn [fst snd] in A1.
      apply KP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a. split.
        + right; left. exists jv. split; [exact IJ| lia].
        + symmetry. apply A_sitesA.shad_shadow_of.
      - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA, PAEF_BLOCK, RERRNO_A.
        unfold amem_rng, SHB, HIGHMEM_LO in PVR. unfold shadow_of, SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (INR : forall P n, AddrAU.seg0_lo <= P -> P + n <= AddrAU.seg0_hi + 0x1000 -> forall a, P <= a < P + n ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges [(AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)] a)
      by (intros P n P1 P2 a Ha; exists (AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000); split; [left; reflexivity| cbn [fst snd]; lia]).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
    split; [| split].
    - destruct TT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & _).
      pose proof (GlobRelroA.relro_desc_shz_artA m' AC) as (DL & DD & DB).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in DL, DD, DB.
      unfold TreesApiF6a.trees_tab_shz. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      repeat match goal with |- _ /\ _ => split end;
        first [ exact DL | exact DD | exact DB
              | eapply (GlobShzTopA.shz0_agreeA _ m m' AGR); [lia| lia| apply INR; lia| eassumption]
              | eapply (GlobShzTopA.shz_agreeA _ m m' AGR); [lia| lia| apply INR; lia| eassumption] ].
    - split; [exact HR|]. pose proof (GlobRelroA.cfg_shz_artA m' AC) as CF.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in CF. exact CF.
    - destruct CK as (C1 & C2 & C3).
      unfold Ck6aStmt.ck_tabs_shz0. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      repeat match goal with |- _ /\ _ => split end;
        (eapply (GlobShzTopA.shz0_agreeA _ m m' AGR); [lia| lia| apply INR; lia| eassumption]).
  Qed.

  Theorem deflateInit2_zcA_ok : ZcHkStmtA.deflateInit2_zcA AI RESV.
  Proof.
    unfold ZcHkStmtA.deflateInit2_zcA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv level
      wb ml strat vp j0 j1 HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ERR ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0
      TT DC CK U2 U1 TRS VPI VER VSH ZSF PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS SLE LR WR MR SR.
                                                       
    apply (ImplAKit.implMDA_mono RNG _ s
             (ZdInitPostZcA.d2z_post0A AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv m)).
    2: { intros r s' RNG' ms' P. eapply (ZdInitPostZcA.post0_post AI); [exact P|].
         intros NL m' HP' KP'.
         exact (w1_keepZ L RNG' (psa_m s') _ _ m m' pv (bv_unsigned sp) HP' PVR KP' TT CK). }
                        
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS, SZ.
    unfold A_i2wStmt.ZSTRM_SIZE_A in *.
    pose proof (proj1 ST) as LO0.
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    destruct PVB as (bz & IZ & Z1 & Z2).
    destruct VSH as (vk & VSK & VOK & VKR).
    destruct (zc_split2Z m pv j0 j1 ZSF) as (ZS0 & ZSW & ZS88 & MSGR & STR0).
    assert (AEF0 : ZdInitLibZcA.aefE m d) by exact (conj AEF ERR).
    assert (HCIZ : ZdInitLibZcA.hook_ciZ CI) by exact (conj HCI ACI_ERRNO).
                                                                                                                      
                                                                                                                   
                                                                                                                 
                                                            
    assert (FIMG' : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of vp) 1).
    { eapply rng_sub; [exact FIMGS| |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (FV : rng RNG vp 1) by (eapply rng_sub; [exact FIMG'| lia| lia]).
    assert (GEO : A_diStmt.adiA_geo spZ lo pv).
    { unfold A_diStmt.adiA_geo, HIGHMEM_LO.
      refine (conj _ (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVR (conj (or_introl PVS) (conj PVI _))))))))); lia. }
    assert (FP : A_diStmt.adiA_fp RNG spZ pv).
    { refine (conj FIMG' (conj _ (conj FPV FPVS'))). eapply rng_sub; [exact FSTK| lia| lia]. }
                                                                                       
    assert (FW : Forall (fun iv => (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= spZ))
                   [(spZ - 176, spZ); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { apply Forall_cons; [right; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|]. apply Forall_nil. }
    assert (DJ : forall X k, 0 <= k -> (X + k <= pv + 48 \/ pv + 88 <= X) -> X + k <= lo ->
                 disjoint_from [(spZ - 176, spZ); (pv + 48, pv + 56); (pv + 64, pv + 88)] X k)
      by (intros X k K0 HX HL; cbn [disjoint_from]; repeat split; try exact I; lia).
    destruct (Deflate.di_bad level Z_DEFLATED wb ml strat) eqn:DB.
    -                                                                      
      assert (RUN : Deflate.deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta. rewrite RUN. cbn [zg_log zg_tick rev replayD].
      apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
      eapply (A_diZcF.adiZ_bad_ok RNG FR fc spZ lo pv _ m level wb ml strat vp vk (A_i2wKitA.bv8 j0 48)
                (A_i2wKitA.bv8 j0 56) ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| exact MSGR| exact STR0
        | exact LR| exact WR| exact MR| exact SR| exact DB| exact VPI| exact VER| exact VSK| exact VOK
        | exact VKR| exact FV| exact FVS| ].
      intros m1 t1' t2' a1' a2' a3' a4' a5' a6' a7' MU1 WM1 MI1 RT1 ST1 ZSW1 SHZ1.
      pose proof (proj1 (stk_split psegs m1 lo (spZ - 176) spZ ST1 ltac:(lia))) as ST1'.
      pose proof (ZdInitMidZcA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1' SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      pose proof MID as (HP1 & SO1 & _ & _ & _ & _ & SZ1 & _ & _ & _ & KEEP1).
      assert (AEF1 : ZdInitLibZcA.aefE m1 d).
      { apply (ZdInitLibZcA.aefE_munchI _ m m1 _ AEF0 MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS88_1.
      unfold ZdInitPostZcA.d2z_post0A. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ RNG)|].
      do 14 eexists. exists FR, fc, m1, (@nil (N * (aptrA * Z))), (@nil ablk3).
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP1|].
      split; [exact SO1|].
      split; [rewrite sd_alloc_n_self0Z; exact (proj1 AEF1)|].
      split; [exact MI1|]. split; [exact RT1|]. split; [exact (proj2 AEF1)|]. split; [exact ST1|]. split; [exact SZ1|].
      split; [exact KEEP1|].
      split; [exact (ZdInitLibZcA.strm_wr_atZ m1 pv _ _ _ _ _ _ _ ZS0_1 ZSW1 ZS88_1)|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR]; lia|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR Z_OK]; lia|].
      split; reflexivity.
    -                                                                               
      assert (DHO : forall ds zr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d)))
                                    (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d) (Deflate.di_wrap wb)
                                    (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                    forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds).
      { intros ds zr E t.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffInitU.def_hdr_ok_init _ (hooksD req_zc G0)
                  (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
        rewrite ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelHzU.dinit_run_r req_zc) G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d)
                   (d_cfg d) DB).
        rewrite E. reflexivity. }
      unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
      rewrite ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelHzU.dinit_run_r req_zc) G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d)
                 (d_cfg d) DB).
      cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitTopZcA1.di_log_consA.
      apply A_zallocA.implMDA_prefix.
      eapply (A_diZcF.adiZ_enter_ok RNG FR fc spZ lo pv _ m level wb ml strat vp vk (A_i2wKitA.bv8 j0 48)
                (A_i2wKitA.bv8 j0 56) ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| exact MSGR| exact STR0
        | exact LR| exact WR| exact MR| exact SR| exact DB| exact VPI| exact VER| exact VSK| exact VOK
        | exact VKR| exact FV| exact FVS| ].
      intros m1 jf0 jf8 jf16 jf24 jf32 t2' a6' a7' MU1 WM1 MI1 RT1 ST1 FR1 ZSW1 SHZ1.
      apply evtF_done.
      pose proof (ZdInitMidZcA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1 SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      assert (AEF1 : ZdInitLibZcA.aefE m1 (sd_alloc_n d (d_alloc_n d))).
      { rewrite sd_alloc_n_self0Z. apply (ZdInitLibZcA.aefE_munchI _ m m1 _ AEF0 MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS88_1.
      exact (ZdInitTopZcA1.after_sA AI RESV HFKB L RNG RNG d s s LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               FR fc lo spZ pv level wb ml strat jf0 jf8 jf16 jf24 jf32 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               DB AN0 AN1 IDS LREL SCH CFG GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCIZ U2 U1 TRS IZ Z1 Z2 MID AEF1 FR1
               ZS0_1 ZSW1 ZS88_1 STR0 SLE DHO).
  Qed.
End Top.
