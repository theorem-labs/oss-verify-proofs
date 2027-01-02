(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ArmReadLemA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
#[local] Abbreviation hset_findA := ASegKitA.hset_findA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation KDEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF.
#[local] Abbreviation DEFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED.

 
 
 
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushReframeAU.
#[local] Abbreviation librep := LR.
#[local] Abbreviation hp := HP.
Section Filing.
Context {rc:runConstT} (oldrep:mem -> DS -> list Z -> list (aptrA*Z*Z) -> list (aptrA*Z*Z) -> Prop).
  Lemma close : forall F RNG (d : DS) s m c (slot : N) z ds n n' m1 sp0,
    ac_lo F + 4096 <= sp0 - 16 -> sp0 <= ac_sp F - 32 -> actx_siteA F -> MemInvAc oldrep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n' < 2^64 ->
    (forall LA LBL, oldrep m d (pws c) LA LBL -> librep m (def_slot_setHS d slot z ds n') (pws c) LA LBL) ->
    munch [(V_A F + 192,V_A F + 576);(sp0-16,sp0)] m m1 -> wmono psegsAUS m m1 ->
    mem_inv psegsAUS m1 ->
    VAT psegsAUS m1 (V_A F) (hsc_HS slot (nthN slot (pws c) 0) n' c) ->
    MemInvAc librep hp AI F RNG (def_slot_setHS d slot z ds n') s m1 (hsc_HS slot (nthN slot (pws c) 0) n' c)
    /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d s m c slot z ds n n' m1 sp0 bottom ceiling AOK MO SL NTH NR' LRN MU WM MI1 V1.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof (vw_h_len _ WF) as WHL.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    pose proof (hs_rel_length hp (d_h d) (mv_h c) HSR) as LM.
    assert (SNL : (N.to_nat slot < 16)%nat) by lia.
    assert (SNM : (N.to_nat slot < length (mv_h c))%nat) by (rewrite <- LM, WHL; exact SNL).
    assert (ZN : Z.to_nat (Z.of_N slot) = N.to_nat slot) by lia.
    pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; exact SNL)) as HRS.
    pose proof NTH as NTH0. rewrite nthN_nth in NTH. rewrite NTH in HRS.
    destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n0] eqn:EC. cbn in HRS. destruct HRS as (HK & HPP & PR & HN).
    assert (PV : nthN slot (pws c) 0 = p) by (rewrite (pws_nthN_hppHS c slot SNM), EC; reflexivity).
    assert (ESN : nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (k, p, n0))
      by (rewrite ZN, (nth_error_nth' (mv_h c) hzero SNM), EC; reflexivity).
    rewrite PV in V1 |- *.
    set (c1 := hsc_HS slot p n' c) in *.
    set (e' := {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n' |}).
    set (d1 := def_slot_setHS d slot z ds n') in *.
    pose proof (sd_h_keepsHS d (set_nthN slot (d_h d) e')) as (DKA & DKT & DKB & DKP & DKC & DKS32 & DKAN & DKST & DKH).
     
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VK0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ VK0) as (VL1 & VL2 & VL3 & VL4).
    unfold SAU_V_OFF, SAU_V_SIZE in VSZ.
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.
    assert (VLO : V_A F + 648 <= ac_lo F) by (clear - VOFF VSZ VL3 ALO; lia).
     
    set (W := [(V_A F + 192,V_A F + 576);(sp0-16,sp0)]) in *.
    assert (WA : warmA F W []).
    { unfold W. apply warmA_cons_V; [lia| unfold SAU_V_SIZE; lia| apply warmA_cons_stk;[exact bottom|lia|apply warmA_nil]]. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HL1 : ac_lo F + 4096 <= ac_sp F - 16) by (unfold ARM_STACK_A in LOS; clear - LOS; lia).
    assert (HW : win_vs F (sp0 - 16) W).
    { unfold W, win_vs. apply Forall_cons; [left; cbn [fst snd]; unfold SAU_V_SIZE; lia| apply Forall_cons;[right;cbn [fst snd];lia|apply Forall_nil]]. }
    assert (HA : win_amem W).
    { eapply win_vs_amem; [exact HW| exact VR| unfold HIGHMEM_LO; clear - bottom ALO AL; lia| clear - SPAB AB47; lia]. }
    assert (DJ : forall a k0, a+k0<=sp0-16 -> (a + k0 <= V_A F \/ V_A F + SAU_V_SIZE <= a) -> disjoint_from W a k0).
    { intros a k0 floor H. unfold W. cbn [disjoint_from]. unfold SAU_V_SIZE in H. split; [lia|split;[lia|exact I]]. }
    assert (DJI : forall a k0, a + k0 <= V_A F -> disjoint_from W a k0) by (intros a k0 H;apply DJ;[lia|left;exact H]).
     
    assert (ST' : stk psegsAUS m1 (ac_lo F) (ac_sp F)).
    { eapply A_dkitF.stk_wmonoA;[exact STK|pose proof (@ATOP_lo rc);lia|exact WM]. }
    assert (SO' : stdout_file m1 (psa_so s)).
    { eapply ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; clear - VIM; lia. }
    assert (SZS0' : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZS0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; clear - LOS ALO AL SPAB AB47; lia. }
    assert (SCR' : scratch_okA m1 d1 LA).
    { eapply scratch_okA_munchD; [exact SCR| exact DKT| exact MU| apply DJI; clear - VIM; lia ..|].
      intros b Hb. assert (HbL' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL') as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL') as (_ & _ & BR).
      apply DJ;unfold SAU_V_SIZE in *;lia. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m1 (zt_sys (d_t d1))).
    { unfold d1, def_slot_setHS. rewrite DKT. eapply sys_cells_imgSAU; [exact M_SYS| exact MU|]. apply DJI. clear - VIM; lia. }
    assert (SB' : sbufs_cellsA m1).
    { eapply sbufs_cellsA_img; [exact M_SBUF| exact MU|]. apply DJI. clear - VIM; lia. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) ->
                  GzBoundS.gz_runU (d_steps d1) g).
    { intros i g Hi Hg. unfold d1, def_slot_setHS in *. rewrite DKST. rewrite DKH in Hg.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nthN_setHS_same in Hg by (rewrite WHL; exact SNL). unfold e' in Hg. cbn in Hg. discriminate Hg.
      - rewrite nthN_setHS_other in Hg by exact NE. exact (M_GZ i g Hi Hg). }
     
    assert (D1E : d1 = sd_h d (set_nth (N.to_nat slot) (d_h d) e')) by (unfold d1, def_slot_setHS; rewrite set_nthN_set_nth; reflexivity).
    assert (C1E : c1 = set_h c (set_nth (N.to_nat slot) (mv_h c) (3, p, n'))) by (unfold c1, hsc_HS; rewrite ZN; reflexivity).
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1).
    { rewrite D1E, C1E. apply vm_rel_hsetHS; [exact REL|].
      unfold e'. cbn. split; [reflexivity|]. split; [exact HPP|]. split; [exact PR| reflexivity]. }
    assert (WF' : vm_wf d1).
    { rewrite D1E. apply vm_wf_hsetHS; [exact WF|]. unfold e'. cbn. split; [change KDEF with 3; lia| exact NR']. }
    assert (LR' : librep m d1 (pws c1) LA LBL).
    { unfold c1. rewrite (pws_hscHS c slot k p n0 n' ESN). apply LRN. exact LR. }
    assert (CKA : mv_arena c1 = mv_arena c) by reflexivity.
    split.
    - exact (DriverAstrPushReframeAU.reframe F RNG d d1 s s m m1 W [] c c1 LA LBL errv MO AOK LR' MU WM WA SI MI1 ST' SO' eq_refl SZS0' SCR' V1
               REL' WF' CKA DKA DKT DKB DKP DKC DKS32 DKAN SYS' SB' GZ').
    - exact (presF_armA AI F RNG s LA LBL m m1 W [] HP AOK MU WM WA SI).
  Qed.
End Filing.
