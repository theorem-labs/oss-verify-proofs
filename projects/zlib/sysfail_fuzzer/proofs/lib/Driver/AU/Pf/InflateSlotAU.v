(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A15_hwalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmHsetSA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation KINF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF.
#[local] Abbreviation DEFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED.

Definition inf_slot (d : DS) (slot : N) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := KINF; h_p := Some (ZO_inf z ds); h_n := n |}).

Definition inf_record (slot : N) (pv n : Z) (c : vmc) : vmc :=
  set_h c (set_nth (Z.to_nat (Z.of_N slot)) (mv_h c) (4, pv, n)).

Lemma pws_inf : forall c slot k p n n', nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (k,p,n) ->
    pws (inf_record slot p n' c)=pws c.
Proof. intros. unfold pws,inf_record,set_h;cbn. eapply ArmHsetSA.pws_setHS;exact H. Qed.
Lemma first_inflate : forall hs (j:nat) p n, nth_error hs j=Some (4,p,n) ->
 (forall (k:nat), (k<j)%nat -> exists kj pj nj, nth_error hs k=Some (kj,pj,nj) /\ ~ (kj=4 /\ pj=p)) ->
 hfind4 hs p=Some j.
Proof.
 induction hs as [|[[key ptr] num] rest IH]; intros [|j] p n at_slot first;try discriminate.
 - inversion at_slot;subst. cbn [hfind4]. now rewrite !Z.eqb_refl.
 - rewrite hfind4_cons. destruct (first 0%nat ltac:(lia)) as (k & q & v & row & ne).
   inversion row;subst k q v.
   destruct ((key =? 4) && (ptr =? p)) eqn:cond.
   + apply Bool.andb_true_iff in cond as [q r];apply Z.eqb_eq in q,r;intuition.
   + rewrite (IH j p n at_slot);[reflexivity|]. intros k small;exact (first (S k) ltac:(lia)).
Qed.
Section ArmHsetSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.

  Hypothesis LR_WORDS_APART : forall m d ps LA LBL (i j : N), librep m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
    h_p (nthN i (d_h d) h_empty) <> None -> h_p (nthN j (d_h d) h_empty) <> None ->
    ~ ((exists fd, h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd)) /\ (exists fd, h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd))) ->
    nthN i ps 0 <> nthN j ps 0.

  Hypothesis REFRAME : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
      MemInvAo librep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
      librep m d' (pws c') LA LBL ->
      munch W m m' -> wmono psegsAUS m m' -> warmA F W S -> scr_ivsA LA S ->
      mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
      stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
      VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
      mv_arena c' = mv_arena c ->
      d_arena d' = d_arena d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
      (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
      MemInvAc librep hp AI F RNG d' s' m' c'.

  Lemma hset_openSA : forall F RNG (d : DS) s m c (slot : N) z ds n,
    actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KINF; h_p := Some (ZO_inf z ds); h_n := n |} ->
    VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ mem_inv psegsAUS m
    /\ 0 < V_A F /\ V_A F + SAU_V_SIZE <= 2^47 /\ V_A F mod 8 = 0 /\ amem_rng (V_A F) SAU_V_SIZE
    /\ ExecF.rng RNG (V_A F) SAU_V_SIZE /\ ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) SAU_V_SIZE))
    /\ 0 < nthN slot (pws c) 0 < 2^64 /\ 0 <= n < 2^64
    /\ hfind4 (mv_h c) (nthN slot (pws c) 0) = Some (N.to_nat slot)
    /\ nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (4, nthN slot (pws c) 0, n).
  Proof.
    intros F RNG d s m c slot z ds n AOK FP MO SL NTH.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof (vw_h_len _ WF) as WHL. pose proof (vw_h _ WF) as WH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).

    assert (WFC : vmc_wf c).
    { assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SLn : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.VAT_lengthsA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP HbL) as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SLn; unfold Prelim.zlength in *; lia. }

    pose proof (hs_rel_length hp (d_h d) (mv_h c) HSR) as LM.
    assert (SNL : (N.to_nat slot < 16)%nat) by lia.
    assert (SNM : (N.to_nat slot < length (mv_h c))%nat) by (rewrite <- LM, WHL; exact SNL).
    assert (ZN : Z.to_nat (Z.of_N slot) = N.to_nat slot) by lia.
    pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; exact SNL)) as HRS.
    pose proof NTH as NTH0. rewrite nthN_nth in NTH. rewrite NTH in HRS.
    destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n0] eqn:EC. cbn in HRS. destruct HRS as (HK & HPP & PR & HN).
    assert (PV : nthN slot (pws c) 0 = p) by (rewrite (pws_nthN_hppHS c slot SNM), EC; reflexivity).
    assert (K3 : k = 4) by (rewrite HK; reflexivity).
    assert (ESN : nth_error (mv_h c) (N.to_nat slot) = Some (4, p, n))
      by (rewrite (nth_error_nth' (mv_h c) hzero SNM), EC, K3, HN; reflexivity).
    assert (NR : 0 <= n < 2^64).
    { pose proof (proj1 (Forall_forall _ _) WH _ (nth_In (d_h d) h_empty ltac:(rewrite WHL; exact SNL))) as (_ & X).
      rewrite NTH in X. cbn in X. exact X. }

    assert (FIND : hfind4 (mv_h c) p = Some (N.to_nat slot)).
    { apply (first_inflate (mv_h c) (N.to_nat slot) p n ESN).
      intros j0 Hj. set (j:=Z.of_nat j0). assert (J0: j0 = Z.to_nat j) by (unfold j;lia). rewrite J0. assert (JR:0<=j<Z.of_N slot) by (unfold j;lia).
      assert (JL : (Z.to_nat j < 16)%nat) by lia.
      assert (JM : (Z.to_nat j < length (mv_h c))%nat) by (rewrite <- LM, WHL; exact JL).
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat j) h_empty hzero HSR ltac:(rewrite WHL; exact JL)) as HRJ.
      rewrite (nth_error_nth' (mv_h c) hzero JM).
      destruct (nth (Z.to_nat j) (mv_h c) hzero) as [[kj pj] nj] eqn:EJ. exists kj, pj, nj. split; [reflexivity|].
      intros (KJ & PJ). cbn in HRJ. destruct HRJ as (HKJ & _ & _ & _).
      assert (EJIN : In (nth (Z.to_nat j) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite WHL; exact JL).
      pose proof (LR_KINDS m d (pws c) LA LBL _ LR EJIN) as (_ & KD & _).
      assert (EJK : h_kind (nth (Z.to_nat j) (d_h d) h_empty) = KINF) by (rewrite <- HKJ, KJ; reflexivity).
      destruct (proj1 KD EJK) as (zj & dsj & EJP).
      assert (JN : N.to_nat (Z.to_N j) = Z.to_nat j) by lia.
      assert (NE : Z.to_N j <> slot) by lia.
      apply (LR_WORDS_APART m d (pws c) LA LBL (Z.to_N j) slot LR ltac:(lia) SL NE).
      - rewrite nthN_nth, JN, EJP. discriminate.
      - rewrite NTH0. cbn. discriminate.
      - intros (_ & (fd & FD)). rewrite NTH0 in FD. cbn in FD. discriminate FD.
      - assert (JMN : (N.to_nat (Z.to_N j) < length (mv_h c))%nat) by (rewrite JN; exact JM).
        rewrite (pws_nthN_hppHS c (Z.to_N j) JMN), JN, EJ, PV. cbn. exact PJ. }
    rewrite PV.
    unfold SAU_V_SIZE in *.
    split; [exact V|]. split; [exact WFC|]. split; [exact SZV|]. split; [exact MI|].
    split; [clear - VIM; lia|].
    split; [clear - VAB AB47; lia|].
    split; [unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [exact VR|]. split; [exact RVV|]. split; [exact RVS|].
    split; [pose proof (LR_HP_NZ _ _ HPP); lia|]. split; [exact NR|].
    split; [exact FIND| rewrite ZN; exact ESN].
  Qed.

  Lemma hset_close_genSA : forall F RNG (d : DS) s m c (slot : N) z ds n n' m1 sp0,
    ac_lo F + 4096 <= sp0 - 16 -> sp0 <= ac_sp F - 32 -> actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KINF; h_p := Some (ZO_inf z ds); h_n := n |} -> 0 <= n' < 2^64 ->
    (forall LA LBL, librep m d (pws c) LA LBL -> librep m (inf_slot d slot z ds n') (pws c) LA LBL) ->
    munch [(V_A F + 192,V_A F + 576);(sp0-16,sp0)] m m1 -> wmono psegsAUS m m1 ->
    mem_inv psegsAUS m1 ->
    VAT psegsAUS m1 (V_A F) (inf_record slot (nthN slot (pws c) 0) n' c) ->
    MemInvAc librep hp AI F RNG (inf_slot d slot z ds n') s m1 (inf_record slot (nthN slot (pws c) 0) n' c)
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
    set (c1 := inf_record slot p n' c) in *.
    set (e' := {| h_kind := KINF; h_p := Some (ZO_inf z ds); h_n := n' |}).
    set (d1 := inf_slot d slot z ds n') in *.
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
    { unfold d1, inf_slot. rewrite DKT. eapply sys_cells_imgSAU; [exact M_SYS| exact MU|]. apply DJI. clear - VIM; lia. }
    assert (SB' : sbufs_cellsA m1).
    { eapply sbufs_cellsA_img; [exact M_SBUF| exact MU|]. apply DJI. clear - VIM; lia. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) ->
                  GzBoundS.gz_runU (d_steps d1) g).
    { intros i g Hi Hg. unfold d1, inf_slot in *. rewrite DKST. rewrite DKH in Hg.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nthN_setHS_same in Hg by (rewrite WHL; exact SNL). unfold e' in Hg. cbn in Hg. discriminate Hg.
      - rewrite nthN_setHS_other in Hg by exact NE. exact (M_GZ i g Hi Hg). }
     
    assert (D1E : d1 = sd_h d (set_nth (N.to_nat slot) (d_h d) e')) by (unfold d1, inf_slot; rewrite set_nthN_set_nth; reflexivity).
    assert (C1E : c1 = set_h c (set_nth (N.to_nat slot) (mv_h c) (4, p, n'))) by (unfold c1, inf_record; rewrite ZN; reflexivity).
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1).
    { rewrite D1E, C1E. apply vm_rel_hsetHS; [exact REL|].
      unfold e'. cbn. split; [reflexivity|]. split; [exact HPP|]. split; [exact PR| reflexivity]. }
    assert (WF' : vm_wf d1).
    { rewrite D1E. apply vm_wf_hsetHS; [exact WF|]. unfold e'. cbn. split; [change KINF with 4; lia| exact NR']. }
    assert (LR' : librep m d1 (pws c1) LA LBL).
    { unfold c1. rewrite (pws_inf c slot k p n0 n' ESN). apply LRN. exact LR. }
    assert (CKA : mv_arena c1 = mv_arena c) by reflexivity.
    split.
    - exact (REFRAME F RNG d d1 s s m m1 W [] c c1 LA LBL errv MO AOK LR' MU WM WA SI MI1 ST' SO' eq_refl SZS0' SCR' V1
               REL' WF' CKA DKA DKT DKB DKP DKC DKS32 DKAN SYS' SB' GZ').
    - exact (presF_armA AI F RNG s LA LBL m m1 W [] HP AOK MU WM WA SI).
  Qed.

   

End ArmHsetSA.
