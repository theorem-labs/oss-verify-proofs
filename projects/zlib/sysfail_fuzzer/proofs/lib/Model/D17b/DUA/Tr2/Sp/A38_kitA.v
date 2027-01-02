(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_u16 H_bounded U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_tr_closeA AFrameWA
     ASpKitS ASpPres ArmKitM1A A4_ubA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub.

Section Kit38.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
   
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  

  Lemma aframe_slots38A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 456) [C8 (wz SHB)]
    /\ rw_cells psegs m (ac_s1 F + 496) [C8 (wz (ac_fr F + A_V_OFF + 176))].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                                (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H0.
    split.
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 57 H0)).
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 62 H0)).
  Qed.

   
  Lemma frame_rngs38A : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    (forall o, 0 <= o -> o + 8 <= 672 -> rngF RNG (ac_s1 F + o) 8)
    /\ rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
  Proof.
    intros F RNG AOK ESP FP. unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in *.
    split; [| exact FIMG].
    intros o O1 O2. eapply rng_sub; [exact FSTK| lia| lia].
  Qed.

   
  Lemma endR38 : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem)
      (ce : vmc) (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell) (n : Z) (fc : bv 32),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn stw h2 fsv) -> afkA F me ->
    presFA AI F (winArmA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fc.
  Proof.
    intros until fc. intros FPK FPe ESP AOK MC FRC AFK PR DI MF NB FC.
    pose proof FPe as (FSTK & _ & _ & _ & _ & FV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    apply A_tr_closeA.arm_endR_introA;
      [ exact FPK | exact FV
      | eapply rng_sub; [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia]
      | unfold MemInvA; exists ce; exact MC | exact FRC | exact AFK | exact PR | exact DI
      | exact (mf_arm_frame n _ _ MF NB) | exact FC ].
  Qed.

  


   
  

  Lemma layout38A : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
    /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP)
    /\ V_A F + VSIZE <= ac_lo F.
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
     
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP).
    { clear - FKF FS AL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (S1R : ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (clear - ALO ALS AAB AB47 ESPn AL; unfold ARM_STACK_A in *; lia).
    split; [exact S1R|]. split; [exact FBL|].
    unfold V_A, A_V_OFF, VSIZE. clear - FBL S1R. lia.
  Qed.

  

  Lemma minvc_vwV38 : forall F2 RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F2 RNG d s m c LA LBL errv -> actx_siteA F2 ->
    munch W m m' -> wmono psegs m m' -> warmA F2 W [] ->
    Forall (fun iv : Z * Z => (V_A F2 <= fst iv /\ snd iv <= V_A F2 + A_V_SIZE)
                              \/ (ac_lo F2 + 4096 <= fst iv /\ snd iv <= ac_sp F2)) W ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F2) (ac_sp F2) ->
    VAT psegs m' (V_A F2) c' -> vm_rel hp (ac_pay F2) (ac_cfg F2) d' c' -> vm_wf d' ->
    A_hsiteA.dkeepA d d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    MemInvAc LIB hp AI glob_shzA F2 RNG d' s m' c' /\ presFA AI F2 (winVA F2) m m'.
  Proof.
    intros F2 RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA FW MI' ST' V' REL' WF' K EAR EHV.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F2 LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    destruct K as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
    assert (VT : V_A F2 + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    assert (VBLK : forall b, In b (ac_lb F2 ++ LA ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F2 \/ V_A F2 + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (DW : forall A0 n0, A0 + n0 <= V_A F2 \/ V_A F2 + A_V_SIZE <= A0 ->
                 A0 + n0 <= ac_lo F2 + 4096 \/ ac_sp F2 <= A0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. apply A4_ubA.disj_ofF4u. eapply Forall_impl; [| exact FW]. intros [l h] [Xv|Xv]; cbn in Xv |- *; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW;
        unfold amem_rng, A_V_SIZE in *; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F2) ARM_STACK_A).
    { unfold ARM_STACK_A. unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. apply DW;
        unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *; clear - RV ALO ALS AL AH AB47 AAB VT; Z.div_mod_to_equations; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply A_hsiteA.scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | |];
        try (apply DW; unfold amem_rng, A_V_SIZE in *; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F2 ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F2 LA LBL m b HP Hb') as (R1 & R2 & R3).
      apply DW; unfold A_V_SIZE in *; lia. }
    split.
    - apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA
               (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full) (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full) GS_ACI ACI_FILE ACI_BUF
               F2 RNG d d' s s m m' W [] c c' LA LBL errv MO AOK MU WM WA);
        [ intros iv [] | exact MI' | exact ST' | exact SO' | reflexivity | exact SZ' | exact SCR' | exact V' | exact REL'
        | exact WF' | exact EAR | exact EHV | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS
        | exact KN ].
    - exact (A_minvA.presF_armA AI F2 RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end)).
  Qed.

  

  Lemma rd8_closeA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 : DS) (K : Z) (d d' : DS) (s : PStateA)
      (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (hv sn st h2 : word)
      (fsv : list cell),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> d' = snd (A_hsiteS.u8DA d) ->
    dinv d -> mf K d0 d -> 0 <= K ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m -> presFA AI F (winVA F) m0 m ->
    VAT psegs m' (V_A F) (set_pc c (u8_pc c)) -> mem_inv psegs m' ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegs m m' ->
    fst (A_hsiteS.u8DA d) = u8_val c (to_bytes (d_prog d))
    /\ MemInvAc LIB hp AI glob_shzA F RNG d' s m' (set_pc c (u8_pc c))
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winVA F) m0 m'
    /\ dinv d' /\ mf K d0 d' /\ A_hsiteA.dkeepA d d'.
  Proof.
    intros F RNG m0 d0 K d d' s m m' c LA LBL errv T X hv sn st h2 fsv AOK ESP MO -> DI MF K0 FSV AF AK PR0 V' MI' MU WM.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO. unfold ARM_STACK_A in S1R.
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PS.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (prstep_dinv d _ PS PCFE DI) as DI1.
    assert (DV16 : forall A0 n0, A0 + n0 <= V_A F + 16 \/ V_A F + 24 <= A0 -> disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [exact H| exact I]).
    assert (AF' : aframeA F T X hv sn st h2 fsv m').
    { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv [(V_A F + 16, V_A F + 24)] m m' FSV AF MU WM).
      apply DV16. right. clear - VLO S1R. lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. apply DV16. right. clear - VLO. lia. }
    destruct (minvc_vwV38 F RNG d (snd (A_hsiteS.u8DA d)) s m m'
                [(V_A F + 16, V_A F + 24)] c (set_pc c (u8_pc c)) LA LBL errv MO AOKs MU WM) as (MC' & PR).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia| apply warmA_nil]. }
    { constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    { exact MI'. }
    { exact STK'. }
    { exact V'. }
    { exact REL1. }
    { exact WF1. }
    { exact K1. }
    { reflexivity. }
    { reflexivity. }
    split; [exact UB|]. split; [exact MC'|]. split; [exact AF'|].
    split; [exact (ASpKitS.afk_keepVA AI F m m' AOK PR AK)|].
    split; [exact (ASpPres.presFA_trans AI F _ _ _ _ PR0 PR)|].
    split; [exact DI1|].
    split; [| exact K1].
    replace K with (K + 0) by lia.
    eapply mf_trans; [exact MF| exact (prstep_mf d _ PS PCFE)| exact K0| lia].
  Qed.

   
  Lemma bounded_snd38 : forall (cap : N) (d : DS),
    snd (ArmKitM1A.boundedDA cap d) = snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d))).
  Proof.
    intros cap d. unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA.
    destruct (A_hsiteS.u8DA d) as [a da]. cbn [fst snd]. destruct (A_hsiteS.u8DA da) as [b db]. reflexivity.
  Qed.

   
   
   

   
  Lemma warmA_V38 : forall F (W : list (Z * Z)),
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W -> warmA F W [].
  Proof.
    intros F W H. induction H as [|[l h] W' H0 _ IH]; [apply warmA_nil|].
    cbn [fst snd] in H0. apply warmA_cons_V; [exact (proj1 H0)| exact (proj2 H0)| exact IH].
  Qed.

  

  Lemma flag_vmc_nb0 : forall (c : vmc) (P : list byte), mv_nbits c = 0 ->
    flag_vmc c P
    = set_bits (set_pc c (u8_pc c)) (Z.shiftr (u8_val c P) 1) 7.
  Proof.
    intros c P E.
    unfold flag_vmc,
      flag_pc,
      flag_bits,
      flag_nbits.
    rewrite E. cbn [Z.eqb].
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u32.u8_val_obyte c P),
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u32.u8_pc_obyte c P).
    reflexivity.
  Qed.

  

  Lemma flag_closeA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 : DS) (K : Z) (d : DS) (s : PStateA)
      (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (hv sn st h2 : word)
      (fsv : list cell) (W : list (Z * Z)),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    dinv d -> mf K d0 d -> 0 <= K ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m -> presFA AI F (winVA F) m0 m ->
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W ->
    VAT psegs m' (V_A F) (flag_vmc c (to_bytes (d_prog d))) ->
    mem_inv psegs m' -> munch W m m' -> wmono psegs m m' ->
    Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
    /\ MemInvAc LIB hp AI glob_shzA F RNG (snd (flagD d)) s m'
         (flag_vmc c (to_bytes (d_prog d)))
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winVA F) m0 m'
    /\ dinv (snd (flagD d)) /\ mf K d0 (snd (flagD d)) /\ A_hsiteA.dkeepA d (snd (flagD d)).
  Proof.
    intros F RNG m0 d0 K d s m m' c LA LBL errv T X hv sn st h2 fsv W AOK ESP MO DI MF K0 FSV AF AK PR0 FW V' MI' MU WM.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO. unfold ARM_STACK_A in S1R.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (FVAL & REL1 & WF1 & K1).
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DJ : forall A0 n0, V_A F + 648 <= A0 -> disjoint_from W A0 n0).
    { intros A0 n0 H. apply A4_ubA.disj_ofF4u. eapply Forall_impl; [| exact FW].
      intros [l h] Xv. cbn [fst snd] in Xv |- *. unfold A_V_SIZE in Xv. right. lia. }
    assert (AF' : aframeA F T X hv sn st h2 fsv m').
    { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv W m m' FSV AF MU WM). apply DJ. clear - VLO S1R. lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. apply DJ. clear - VLO. lia. }
    destruct (minvc_vwV38 F RNG d (snd (flagD d)) s m m' W c
                (flag_vmc c (to_bytes (d_prog d)))
                LA LBL errv MO AOKs MU WM) as (MC' & PR).
    { exact (warmA_V38 F W FW). }
    { eapply Forall_impl; [| exact FW]. intros iv Xv. left. exact Xv. }
    { exact MI'. }
    { exact STK'. }
    { exact V'. }
    { exact REL1. }
    { exact WF1. }
    { exact K1. }
    { reflexivity. }
    { reflexivity. }
    split; [exact FVAL|]. split; [exact MC'|]. split; [exact AF'|].
    split; [exact (ASpKitS.afk_keepVA AI F m m' AOK PR AK)|].
    split; [exact (ASpPres.presFA_trans AI F _ _ _ _ PR0 PR)|].
    split; [exact (flagD_dinv d DI)|].
    split; [| exact K1].
    replace K with (K + 0) by lia.
    eapply mf_trans; [exact MF| exact (flagD_mf d PCFE)| exact K0| lia].
  Qed.
End Kit38.
