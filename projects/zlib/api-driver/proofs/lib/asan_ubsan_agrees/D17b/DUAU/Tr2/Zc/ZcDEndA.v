                                                                                                                   
                                                                                                                                                                                                           
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             
                                                                                                                    
                                                                                                             
                                                                                                                    
                                                                                
                                                                                                                      
                                                      
                                                                                                                       
                                                                                               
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sdbF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdKillA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcFreeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation wz z := (Z_to_bv 64 z).

                                                                                                        
Lemma ids_ne_apartZ : forall (L : N -> option ablk3) b1 b2 blk1 blk2 A1 A2 n1 n2,
  L b1 = Some blk1 -> L b2 = Some blk2 -> A1 = snd (fst blk1) -> A2 = snd (fst blk2) -> 0 < n1 -> 0 < n2 ->
  (A1 + n1 <= A2 \/ A2 + n2 <= A1) -> b1 <> b2.
Proof. intros L b1 b2 blk1 blk2 A1 A2 n1 n2 H1 H2 E1 E2 N1 N2 AP E. subst b2. rewrite H1 in H2. injection H2 as <-. lia. Qed.

                                                                                                                   
                                                                                                                 
Lemma kd_entryZ : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC)
    m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL) HA pv z ds ->
  exists (kP kH kR kW kS : ablk3) (iP iH iR iW : N),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_blk ds = Some iP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head_blk ds = Some iH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_blk ds = Some iR /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_blk ds = Some iW
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_self_blk ds) = Some kS /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL iP = Some kP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL iH = Some kH
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL iR = Some kR /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL iW = Some kW
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdEndZcA.ade_cellsZ m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status ds) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kH) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kR) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kW)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds = false /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status ds) /\ pv mod 8 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS mod 16 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) 128
    /\ (pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 128 <= pv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112
    /\ List.NoDup [iP; iH; iR; iW; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_self_blk ds].
Proof.
  intros m bl LBL HA pv z ds (ds' & DQ & (S & p & gh & SAt) & R4 & LEG & SYM).
  destruct SAt as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  destruct BL as ((kS & LS & ES & RS) & (iW & EWi & (kW & LW & EWa & RW)) & (iR & ERi & (kR & LR & ERa & RR))
                  & (iH & EHi & (kH & LH & EHa & RH)) & (iP & EPi & (kP & LP & EPa & RP)) & BOUT).
  unfold ZcHkStmtA.HKA_ZC in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *.
  rewrite Z.add_0_r in ES, EWa, ERa, EHa, EPa.
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _).
  pose proof DI as DI'. unfold ZdRepA.dsk_invA in DI'.
  destruct DI' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & PSI & PSM & _).
  destruct WR as (WRS & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in RS, WRS, S47, SAM.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
  rewrite ESF in LS. rewrite EW in EWi. rewrite EP in ERi. rewrite EH in EHi. rewrite EB in EPi.
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8.
  pose proof (DS6a.ds6a_pending_buf _ _ _ _ SC) as C16. pose proof (DS6a.ds6a_window _ _ _ _ SC) as C96.
  pose proof (DS6a.ds6a_prev _ _ _ _ SC) as C112. pose proof (DS6a.ds6a_head _ _ _ _ SC) as C120.
  cbn [ds_status set_gzhead] in C8. rewrite EST in C8. rewrite PS in C0.
  rewrite EPa in C16. rewrite EWa in C96. rewrite ERa in C112. rewrite EHa in C120.
  assert (SB : 0 <= S /\ S + 5968 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  destruct AP as (AP0 & ASf & AWf & APf & AHf & _). pose proof (Forall_inv AP0) as APS. cbn [fst snd] in APS.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in APS.
                                                                      
  assert (NDF : List.NoDup [iP; iH; iR; iW; ds_self_blk ds]).
  { destruct DZ as (WB & HB & WS & _ & HS & _ & _ & LBz & _ & AWl & APl & AHl & ABl & _).
    pose proof (Z.pow_pos_nonneg 2 (ds_w_bits ds') ltac:(lia) ltac:(lia)) as PW.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds') ltac:(lia) ltac:(lia)) as PH.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds' - 1) ltac:(lia) ltac:(lia)) as PL.
    assert (NW : 0 < arr_len (ds_window ds')) by lia. assert (NP : 0 < 2 * arr_len (ds_prev ds')) by lia.
    assert (NH : 0 < 2 * arr_len (ds_head ds')) by lia. assert (NB : 0 < arr_len (ds_pending_buf ds')) by lia.
    assert (NS : 0 < 5968) by lia.
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *.
    constructor; [| constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]].
    - intros [E|[E|[E|[E|[]]]]].
      + exact (ids_ne_apartZ _ iH iP kH kP _ _ _ _ LH LP EHa EPa NH NB ltac:(lia) E).
      + exact (ids_ne_apartZ _ iR iP kR kP _ _ _ _ LR LP ERa EPa NP NB ltac:(lia) E).
      + exact (ids_ne_apartZ _ iW iP kW kP _ _ _ _ LW LP EWa EPa NW NB ltac:(lia) E).
      + exact (ids_ne_apartZ _ (ds_self_blk ds) iP kS kP _ _ _ _ LS LP ES EPa NS NB ltac:(lia) E).
    - intros [E|[E|[E|[]]]].
      + exact (ids_ne_apartZ _ iR iH kR kH _ _ _ _ LR LH ERa EHa NP NH ltac:(lia) E).
      + exact (ids_ne_apartZ _ iW iH kW kH _ _ _ _ LW LH EWa EHa NW NH ltac:(lia) E).
      + exact (ids_ne_apartZ _ (ds_self_blk ds) iH kS kH _ _ _ _ LS LH ES EHa NS NH ltac:(lia) E).
    - intros [E|[E|[]]].
      + exact (ids_ne_apartZ _ iW iR kW kR _ _ _ _ LW LR EWa ERa NW NP ltac:(lia) E).
      + exact (ids_ne_apartZ _ (ds_self_blk ds) iR kS kR _ _ _ _ LS LR ES ERa NS NP ltac:(lia) E).
    - intros [E|[]].
      exact (ids_ne_apartZ _ (ds_self_blk ds) iW kS kW _ _ _ _ LS LW ES EWa NS NW ltac:(lia) E).
    - intros []. }
  destruct SH as (SHP & _). rewrite PS in SHP.
  rewrite PS in PSM.
  exists kP, kH, kR, kW, kS, iP, iH, iR, iW.
  split; [exact EPi|]. split; [exact EHi|]. split; [exact ERi|]. split; [exact EWi|].
  split; [exact LS|]. split; [exact LP|]. split; [exact LH|]. split; [exact LR|]. split; [exact LW|].
  unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { unfold ZdEndZcA.ade_cellsZ, ZdEndZcA.ade_strmZ, ade_strm. rewrite <- ES.
    split.
    { apply A_sdbF.rw_cons; [exact CST|]. cbn [csize].
      apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
      apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZF]; unfold ZcFreeA.A_ZCFREE; lia|]. cbn [csize].
      eapply A_sdbF.rw_at_eq; [| exact COP]; lia. }
    split.
    { apply A_sdbF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_sdbF.rw_of_cell8; [exact C0 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia].
      - cbn [csize]. eapply A_sdbF.rw_at_eq; [| apply A_sdbF.rw_of_cell4;
          [exact C8 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
    split; [apply A_sdbF.rw_of_cell8; [exact C16 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply A_sdbF.rw_of_cell8; [exact C96 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply A_sdbF.rw_of_cell8; [exact C112 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    apply A_sdbF.rw_of_cell8; [exact C120 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]. }
  destruct LEG as (CHK & _).
  split; [exact CHK|]. split; [exact (ZdKillA1.drk_status_of_checkA ds CHK)|]. split; [exact PV8|].
  rewrite <- ES.
  split; [exact PSM|]. split; [exact S16|]. split; [exact SIH|].
  split; [unfold amem_rng in *; lia|].
  split; [lia|]. split; [exact SHP| exact NDF].
Qed.

Section ZcDEnd.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
                                                               
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.

  Theorem deflateEnd_zcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.deflateEnd_hkA AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc.
  Proof.
    unfold ZcHkStmtA.deflateEnd_hkA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo HA ds z pv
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
    unfold A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    unfold A_d2wStmt.D2W_STACK_A in SZW.
                                              
    destruct (kd_entryZ m (d_blocks d) LBL HA pv z ds SR)
      as (kP & kH & kR & kW & kS & iP & iH & iR & iW & EP & EH & ER & EW & BS & BP & BH & BR & BW & SSZ & CELLS & CHK
          & STOK & _ & PVM & S16 & SIH & SAM & APT & SZP & NDF).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HP (In_LBL_heapA LB LBL FK kS INS)) as (BKs & BNs & BTs & BMs & RKS & RKSS & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RKSS.
    rewrite !Z.shiftr_div_pow2 in RKSS by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia). change (2 ^ 3) with 8 in RKSS.
                                                     
    assert (SH0 : forall a, shadow_of a = a / 8 + SHB) by (intros a; apply A_minvA.shadow_of_div).
    assert (GEO : adeA_geo SP lo pv (ab3_addr kS)).
    { unfold adeA_geo. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SAM |- *. unfold HIGHMEM_LO in LOH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
      repeat split; try lia; Z.div_mod_to_equations; lia. }
    assert (FP : adeA_fp RNG SP pv (ab3_addr kS)).
    { unfold adeA_fp.
      split; [exact FIMG|].
      split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      split; [eapply rng_sub; [exact FPV| lia| lia]|].
      split.
      { eapply rng_sub; [exact FPVS| rewrite !SH0; Z.div_mod_to_equations; lia|].
        rewrite !SH0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations; lia. }
      split; [eapply rng_sub; [exact RKS| unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia]|].
      eapply rng_sub; [exact RKSS| |]; rewrite SH0; unfold SHB in *; unfold amem_rng, HIGHMEM_LO in SAM;
        unfold ab3_addr, ab3_size in *; Z.div_mod_to_equations; lia. }
                            
    assert (EFR : ZcHkStmtA.zc_de_freesA ds = [iP; iH; iR; iW; ds_self_blk ds]).
    { unfold ZcHkStmtA.zc_de_freesA, oblkA. rewrite EP, EH, ER, EW. reflexivity. }
    rewrite EFR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (ZdEndZcA.dend_walkZ_ok AI RESV L RNG d s LB LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc SP lo ds z pv 0 bzb kP kH kR kW kS iP iH iR iW (ds_self_blk ds)
               HP LR NDB MI ST RT LOA ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia)
               SP16 STOP FSTK TRS INZ Z1 Z2 PV8 ltac:(lia) GEO FP PVL SZP
               eq_refl EP EH ER EW BS BP BH BR BW NDF SSZ CELLS CHK STOK). }
    intros [zr d'] s' RNG' ms' (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                                & EMS & EZR & ED & HA' & SO' & MI' & ST' & RT' & ZS' & KP).
    cbn [fst snd] in EZR, ED. subst zr d' ms'.
    split; [exact LE|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split.
    {                                                                              
      f_equal. }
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
    { unfold stk_shz0 in *. unfold A_d2wStmt.D2W_STACK_A in *.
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
End ZcDEnd.
