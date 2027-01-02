                                                                                                                   
                                                                                                                                                                                                           
                                                                                                                   
                        
                                                                                                                    
                                                                                                                    
                                                                                                                   
                                                                                                              
                                                                                      
                                                                                                            
                                                                                                                     
                                                                                                                    
                                                                                                                     
                                                                                                                  
                                                                                             
                                                                               
                                                                                                                       
                                                                      
                                                                                                                       
                                                                                       
                                                                                                                      
                                                      
                                                                                                                       
                                                              
                                                                                                                      
                                                 
                                                                                                                    
                                                       
                                                                                                                     
                                                                                                                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiKillA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sdbF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiEndZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation wz z := (Z_to_bv 64 z).

                                                                                                                    
Lemma ki_entryZ : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : zstrm) (st : inflate_state),
  ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
    m (bmapA bl LBL) HA pv z st ->
  exists (kS : ablk3) (W : Z),
    bmapA bl LBL (is_self_blk st) = Some kS /\ ab3_addr kS + 7176 <= ab3_addr kS + ab3_size kS
    /\ match is_window_blk st with
       | Some iW => exists kW, bmapA bl LBL iW = Some kW /\ W = ab3_addr kW /\ iW <> is_self_blk st
       | None => W = 0
       end
    /\ rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS) AddrAU.f_zcalloc AddrAU.f_zcfree 0)
    /\ rw_cells psegs m (ab3_addr kS) [C8 (wz pv); C4 (wz (is_mode st))]
    /\ rw_cells psegs m (ab3_addr kS + 88) [C8 (wz W)]
    /\ IE_HEAD <= is_mode st <= IE_SYNC /\ Inflate.inflateStateCheck st = false /\ pv mod 8 = 0
    /\ amem_rng pv 112 /\ ab3_addr kS mod 16 = 0 /\ AddrAU.img_hi <= ab3_addr kS /\ amem_rng (ab3_addr kS) 7176
    /\ (pv + 112 <= ab3_addr kS \/ ab3_addr kS + 7176 <= pv)
    /\ shz0 psegs m pv 112 /\ shz0 psegs m (ab3_addr kS) 7176.
Proof.
  intros m bl LBL HA pv z st (st' & SQ & S & W & h & SAt).
  destruct (ZiKillA1.seq_core3A st st' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.seqr_seq _ _ SQ))
    as (EMD & ESF & EWB).
  destruct SAt as (ZS & GZ & SC & LENS & WORK & CODES & WIN & RG & BLK & WR & APT & IV & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  unfold ZcHkStmtA.HKA_ZC in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *.
  destruct BLK as ((kS & LS & ES & RS) & GW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in RS.
  destruct WR as (WRS & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WRS.
  pose proof IV as (S16 & SIH & S47 & SAM & PVI & PVM & WZ & WFACT & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
  destruct APT as (APS & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APS, APW.
  destruct SH as (SHP & SHS & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SHS.
  destruct RG as (MR & _). unfold HEAD, SYNC in MR.
  rewrite ESF in LS. rewrite EWB in GW. rewrite EMD in MR.
  assert (MS : MemRel.mapped m S 7176) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0.
  pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8.
  pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C72.
  cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in C0, C8, C72. rewrite EMD in C8.
  assert (SB : 0 <= S /\ S + 7176 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  rewrite Z.add_0_r in ES.
  exists kS, W.
  split; [exact LS|]. unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { destruct (is_window_blk st) as [iW|] eqn:EWI; cbn [ZRepA.ogrant_atA] in GW; [| exact GW].
    destruct GW as (kW & LW & EW' & LWS). rewrite Z.add_0_r in EW'.
    exists kW. split; [exact LW|]. split; [unfold ab3_addr; exact EW'|].
    intros E. subst iW.
    rewrite LS in LW. injection LW as <-.
    assert (WN : W <> 0) by (intros W0; apply (proj1 WZ) in W0; rewrite EWB in W0; congruence).
    destruct (WFACT WN) as (WB & WL & _).
    pose proof (Z.pow_pos_nonneg 2 (is_wbits st') ltac:(lia) ltac:(lia)) as WP.
    destruct (APW WN) as (_ & [A1|A1]); lia. }
  rewrite <- ES.
  split.
  { unfold aie_strm.
    apply A_sdbF.rw_cons; [exact CST|]. cbn [csize].
    apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
    apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZF]; lia|]. cbn [csize].
    eapply A_sdbF.rw_at_eq; [| exact COP]; lia. }
  split.
  { apply A_sdbF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_sdbF.rw_of_cell8; [exact C0 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia].
    - cbn [csize]. eapply A_sdbF.rw_at_eq; [| apply A_sdbF.rw_of_cell4;
        [exact C8 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
  split; [apply A_sdbF.rw_of_cell8; [exact C72 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
  split; [unfold IE_HEAD, IE_SYNC; lia|].
  split; [unfold Inflate.inflateStateCheck; unfold HEAD, SYNC; apply orb_false_iff; split; apply Z.ltb_ge; lia|].
  split; [exact PV8|]. split; [exact PVM|]. split; [exact S16|]. split; [exact SIH|]. split; [exact SAM|].
  split; [lia|]. split; [exact SHP| exact SHS].
Qed.

                                                                 
Lemma zc_ie_frees_eq : forall ist, ZcHkStmtIA.zc_ie_freesA ist = ie_freesA ist.
Proof. intros ist. unfold ZcHkStmtIA.zc_ie_freesA, ie_freesA, oblkA. destruct (is_window_blk ist); reflexivity. Qed.

Section ZcIEnd.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
                                                               
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.

  Theorem inflateEnd_zcA : ZcHkStmtIA.inflateEnd_hkA AI RESV ZcHkStmtA.HKA_ZC req_zc.
  Proof.
    unfold ZcHkStmtIA.inflateEnd_hkA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo HA ist z pv
      SR HP LR NDB MI RT (errv & ERR) ST LOA LOH LOS STOP SP16 SZW ETP RA2 FC TRS PV8 PVI PVL (bzb & INZ & Z1 & Z2)
      FSTK FSTKS FIMG FIMGS FPV FPVS.
    subst tp. unfold A_i2wStmt.ZSTRM_SIZE_A in PVL, Z2, FPV, FPVS.
    pose proof (Z_to_bv_bv_unsigned sp) as ESP.
    remember (bv_unsigned sp) as SP eqn:ESP0.
    symmetry in ESP. subst sp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold ZcHkStmtIA.IEZ_LO_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    unfold ZcHkStmtIA.IEZ_STACK_A, A_d2wStmt.D2W_STACK_A in SZW.
                                              
    destruct (ki_entryZ m (d_blocks d) LBL HA pv z ist SR)
      as (kS & W & BS & SSZ & WIN & ZS & CS0 & CW & MR & CHK & _ & PVM & S16 & SIH & SAM & APT & SZP & SZS).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HP (In_LBL_heapA LB LBL FK kS INS)) as (BKs & BNs & BTs & BMs & RKS & RKSS & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RKSS.
    rewrite !Z.shiftr_div_pow2 in RKSS by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia). change (2 ^ 3) with 8 in RKSS.
                                   
    unfold ZcHkStmtIA.IEZ_FREE_RAS in TRS.
    pose proof (Forall_inv TRS) as TW. pose proof (Forall_inv (Forall_inv_tail TRS)) as TS.
    change (AddrAU.f_inflateEnd + 0x138) with A_IE_RA_W in TW. change (AddrAU.f_inflateEnd + 0x168) with A_IE_RA_S in TS.
                                                                   
    assert (SH0 : forall a, shadow_of a = a / 8 + SHB) by (intros a; apply A_minvA.shadow_of_div).
    assert (GEO : aieA_geo SP lo pv (ab3_addr kS)).
    { unfold aieA_geo. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SAM |- *. unfold HIGHMEM_LO in LOH.
      repeat split; try lia. }
    assert (FP : aieA_fp RNG SP pv (ab3_addr kS)).
    { unfold aieA_fp.
      split; [exact FIMG|].
      split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      split; [eapply rng_sub; [exact FPV| lia| lia]|].
      split.
      { eapply rng_sub; [exact FPVS| rewrite !SH0; Z.div_mod_to_equations; lia|].
        rewrite !SH0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations; lia. }
      split; [eapply rng_sub; [exact RKS| lia| lia]|].
      eapply rng_sub; [exact RKSS| |]; rewrite SH0; unfold SHB in *; unfold amem_rng, HIGHMEM_LO in SAM;
        Z.div_mod_to_equations; lia. }
    assert (SZP56 : shz0 psegs m (pv + 56) 32)
      by (eapply (ShadowKitA.shz0_sub psegs m pv 112); [| | | | | exact SZP]; unfold amem_rng, SHB, HIGHMEM_LO in PVM; lia).
    assert (SZS80 : shz0 psegs m (ab3_addr kS) 96)
      by (eapply (ShadowKitA.shz0_sub psegs m (ab3_addr kS) 7176); [| | | | | exact SZS];
          unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
                            
    rewrite zc_ie_frees_eq.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (ZiEndZcA.iend_walkZ_ok AI RESV L RNG d s LB LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc SP lo ist z pv 0 (is_mode ist) W bzb kS
               HP LR NDB MI ST RT LOA ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia) SP16 STOP FSTK TW TS INZ Z1 Z2 PV8 ltac:(lia) GEO FP SZP56 SZS80 PVL
               BS ltac:(lia) WIN ZS CS0 CW MR CHK). }                                                               
    intros [zr d'] s' RNG' ms' (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                                & EMS & EZR & ED & HA' & SO' & MI' & ST' & RT' & ZS' & KP).
    cbn [fst snd] in EZR, ED. subst zr d' ms'.
    split; [exact LE|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split; [reflexivity|].
    split; [exact FC|].
    split; [reflexivity|].
    split; [reflexivity|].
    split; [exact HA'|].
    split; [exact SO'|].
    split; [exact MI'|].
    split; [exact RT'|].
                                                          
    split.
    { exists errv. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|].
      intros x Hx. cbn [cells_size csize] in Hx. destruct ACI_ERRNO as (iv & IN & L1 & H1).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      destruct (KP x) as [E Wv].
      - unfold RERRNO_A in *. lia.
      - right; left. exists iv. split; [exact IN| lia].
      - unfold RERRNO_A in *. lia.
      - apply A_zallocA.rd_keep_eq; assumption. }
    split; [exact ST'|].
                                                                                                     
    split.
    { unfold stk_shz0 in *. unfold ZcHkStmtIA.IEZ_STACK_A, A_d2wStmt.D2W_STACK_A in *.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA m m' (SP - 8192) 8192); [| lia| lia|].
      { exact SZW. }
      intros a' Ha'.
      destruct (KP (shadow_of a')) as [E Wv].
      - rewrite SH0. unfold SHB. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [left; lia| symmetry; apply A_sitesA.shad_shadow_of].
      - rewrite SH0. unfold amem_rng, SHB, HIGHMEM_LO in PVM. unfold SHB. Z.div_mod_to_equations. lia.
      - apply A_zallocA.rd_keep_eq; assumption. }
    split; [exact ZS'|].
    intros a Ha HC NX.
    apply KP; [exact Ha| exact HC| lia].
  Qed.
End ZcIEnd.
