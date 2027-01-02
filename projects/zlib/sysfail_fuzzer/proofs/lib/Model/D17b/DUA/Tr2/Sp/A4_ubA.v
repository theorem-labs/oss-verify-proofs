(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require AFrameWA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteA A8_tailA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option BvBase.byte).    

 
Lemma disj_ofF4u : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.

Section Fr4A.
  Context {rc : runConstT}.

   
  Lemma aframe_keep4A : forall F T X hv sn st h2 fsv (W : list (Z * Z)) (m m' : mem),
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_s1 F) 704 -> aframeA F T X hv sn st h2 fsv m'.
  Proof.
    intros F T X hv sn st h2 fsv W m m' FSV AF MU WM DJ. unfold aframeA in *.
    eapply rw_cells_transport; [exact AF| exact MU| exact WM|].
    rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV). exact DJ.
  Qed.
End Fr4A.



#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Section Ub4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  

  Lemma minvc_vw4u : forall F2 RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F2 RNG d s m c LA LBL errv -> actx_siteA F2 ->
    munch W m m' -> wmono psegs m m' -> warmA F2 W [] ->
    Forall (fun iv : Z * Z => (V_A F2 + 16 <= fst iv /\ snd iv <= V_A F2 + 24)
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
    assert (DW : forall A0 n0, A0 + n0 <= V_A F2 + 16 \/ V_A F2 + 24 <= A0 ->
                 A0 + n0 <= ac_lo F2 + 4096 \/ ac_sp F2 <= A0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. apply disj_ofF4u. eapply Forall_impl; [| exact FW]. intros [l h] [X|X]; cbn in X |- *; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW;
        unfold amem_rng, A_V_SIZE in *; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F2) ARM_STACK_A).    
    { unfold ARM_STACK_A, stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. apply DW;
        unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *; clear - RV ALO ALS AL AH AB47 AAB VT; Z.div_mod_to_equations; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply A_hsiteA.scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | |];
        try (apply DW; unfold amem_rng, A_V_SIZE in *; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F2 ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F2 LA LBL m b HP Hb') as (R1 & R2 & R3).
      apply DW; unfold A_V_SIZE in *; lia. }
    split.
    - apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA A8_tailA.lr_frame_full A8_tailA.lr_vm_full GS_ACI ACI_FILE ACI_BUF
               F2 RNG d d' s s m m' W [] c c' LA LBL errv MO AOK MU WM WA);
        [ intros iv [] | exact MI' | exact ST' | exact SO' | reflexivity | exact SZ' | exact SCR' | exact V' | exact REL'
        | exact WF' | exact EAR | exact EHV | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS
        | exact KN ].
    - exact (A_minvA.presF_armA AI F2 RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end)).
  Qed.
End Ub4A.
