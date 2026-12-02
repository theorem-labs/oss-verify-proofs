(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzArithA ArmReadLemA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation KDEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF.
#[local] Abbreviation DEFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED.

 
 
 
 
Definition def_slot_setHS (d : DS) (slot : N) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |}).

 
Definition hsc_HS (slot : N) (pv n : Z) (c : vmc) : vmc :=
  set_h c (set_nth (Z.to_nat (Z.of_N slot)) (mv_h c) (3, pv, n)).

Lemma sd_h_keepsHS : forall (d : DS) h,
  d_arena (sd_h d h) = d_arena d /\ d_t (sd_h d h) = d_t d /\ d_blocks (sd_h d h) = d_blocks d
  /\ d_prog (sd_h d h) = d_prog d /\ d_cfg (sd_h d h) = d_cfg d /\ d_sched32 (sd_h d h) = d_sched32 d
  /\ d_alloc_n (sd_h d h) = d_alloc_n d /\ d_steps (sd_h d h) = d_steps d /\ d_h (sd_h d h) = h.
Proof. intros d h. destruct d. repeat split; reflexivity. Qed.

Lemma Forall_set_nthHS {A} : forall (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof.
  intros P l. induction l as [|x l IH]; intros [|i] v FA PV; cbn; try exact FA.
  - inversion FA; subst. constructor; assumption.
  - inversion FA; subst. constructor; [assumption| apply IH; assumption].
Qed.

Lemma hs_rel_setHS : forall hp (dh : list (handle zobj)) (mh : list (Z * Z * Z)) i e x,
  hs_rel hp dh mh -> h_rel hp e x -> hs_rel hp (set_nth i dh e) (set_nth i mh x).
Proof.
  intros hp dh. induction dh as [|e0 dh IH]; intros mh i e x R HR.
  - destruct mh as [|x0 mh]; [destruct i; cbn; exact I| cbn in R; contradiction].
  - destruct mh as [|x0 mh]; [cbn in R; contradiction|]. cbn in R. destruct R as [R0 R1].
    destruct i as [|i]; cbn; [split; [exact HR| exact R1]| split; [exact R0| apply IH; [exact R1| exact HR]]].
Qed.

Lemma pws_setHS : forall (l : list (Z * Z * Z)) i k p n k' n', nth_error l i = Some (k, p, n) ->
  map (fun x : Z * Z * Z => snd (fst x)) (set_nth i l (k', p, n')) = map (fun x : Z * Z * Z => snd (fst x)) l.
Proof.
  intros l. induction l as [|y l IH]; intros [|i] k p n k' n' E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - f_equal. eapply IH. exact E.
Qed.

Lemma pws_hscHS : forall c slot k p n n', nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (k, p, n) ->
  pws (hsc_HS slot p n' c) = pws c.
Proof. intros c slot k p n n' E. unfold hsc_HS, pws, set_h. cbn [mv_h]. eapply pws_setHS. exact E. Qed.

Lemma pws_nthN_hppHS : forall c (s : N), (N.to_nat s < length (mv_h c))%nat ->
  nthN s (pws c) 0 = snd (fst (nth (N.to_nat s) (mv_h c) hzero)).
Proof.
  intros c s HL. rewrite nthN_nth. unfold pws.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) hzero (N.to_nat s)).
  apply nth_indep. rewrite length_map. exact HL.
Qed.

Lemma vm_rel_hsetHS : forall hp PAY CFG (d : DS) c i e x, vm_rel hp PAY CFG d c -> h_rel hp e x ->
  vm_rel hp PAY CFG (sd_h d (set_nth i (d_h d) e)) (set_h c (set_nth i (mv_h c) x)).
Proof.
  intros hp PAY CFG d c i e x R HR. destruct d. unfold vm_rel, set_h in *. cbn in *.
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
  repeat (split; [assumption|]). split; [apply hs_rel_setHS; assumption|]. split; assumption.
Qed.

Lemma vm_wf_hsetHS : forall (d : DS) i e, vm_wf d -> 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64 ->
  vm_wf (sd_h d (set_nth i (d_h d) e)).
Proof.
  intros d i e W He. destruct d. destruct W. constructor; cbn in *;
    first [ assumption
          | rewrite length_set_nth; assumption
          | apply Forall_set_nthHS; assumption ].
Qed.

Lemma nthN_setHS_same {A} : forall (l : list A) (i : N) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros l i v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.

Lemma nthN_setHS_other {A} : forall (l : list A) (i j : N) v dflt, j <> i -> nthN j (set_nthN i l v) dflt = nthN j l dflt.
Proof. intros l i j v dflt H. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.

 
Lemma hset_findA_firstHS : forall (hs : list (Z * Z * Z)) (c : nat) (t s pv n : Z),
  0 <= t <= s -> s < t + Z.of_nat c ->
  (forall j, t <= j < s -> exists k p n', nth_error hs (Z.to_nat j) = Some (k, p, n') /\ ~ (k = 3 /\ p = pv)) ->
  nth_error hs (Z.to_nat s) = Some (3, pv, n) ->
  hset_findA hs t c pv = Some s.
Proof.
  intros hs c. induction c as [|c IH]; intros t s pv n T S PRE AT; [lia|].
  cbn [hset_findA].
  destruct (Z.eq_dec t s) as [->|NE].
  - rewrite AT, !Z.eqb_refl. reflexivity.
  - destruct (PRE t ltac:(lia)) as (k & p & n' & E & NK). rewrite E.
    destruct (Z.eqb_spec k 3) as [K3|K3]; destruct (Z.eqb_spec p pv) as [P|P]; cbn [andb];
      [exfalso; apply NK; split; assumption| ..];
      (apply (IH (t + 1) s pv n); [lia| lia| intros j Hj; apply PRE; lia| exact AT]).
Qed.

Section ArmHsetSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
   
  Hypothesis LR_WORDS_APART : forall m d ps LA LBL (i j : N), librep m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
    h_p (nthN i (d_h d) h_empty) <> None -> h_p (nthN j (d_h d) h_empty) <> None ->
    ~ ((exists fd, h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd)) /\ (exists fd, h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd))) ->
    nthN i ps 0 <> nthN j ps 0.
   
  Hypothesis LR_DEF_HN_CLEAR : forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.INIT_STATE
     \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.GZIP_STATE) ->
    librep m (def_slot_setHS d slot z ds (Z.land n (Z.lnot DEFU))) ps LA LBL.
   
  Hypothesis LR_DEF_HN_SET : forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    librep m (def_slot_setHS d slot z ds (Z.lor n DEFU)) ps LA LBL.
   
  Hypothesis REFRAME : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
      MemInvAo librep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
      librep m d' (pws c') LA LBL ->
      munch W m m' -> wmono psegsAS m m' -> warmA F W S -> scr_ivsA LA S ->
      mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
      stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
      VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
      mv_arena c' = mv_arena c ->
      d_arena d' = d_arena d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
      (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
      MemInvAc librep hp AI F RNG d' s' m' c'.

   
  Lemma presFA_weakenHS : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) ->
    presFA AI F W m m' -> presFA AI F W' m m'.
  Proof.
    intros F W W' m m' INC P a Ha HC. apply P; [exact Ha|]. unfold aclientA in *.
    destruct HC as [(H1 & H2)|[H|[(b & Hb & H1 & H2)|[H|(a' & H1 & H2 & H3)]]]].
    - left. split; [exact H1| intros X; apply H2, INC, X].
    - right; left; exact H.
    - right; right; left. exists b. split; [exact Hb| split; [exact H1| intros X; apply H2, INC, X]].
    - right; right; right; left; exact H.
    - right; right; right; right. exists a'. split; [exact H1| split; [intros X; apply H2, INC, X| exact H3]].
  Qed.
  Lemma presFA_winArmHS : forall F FB m m',
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof. intros F FB m m' P. apply (presFA_weakenHS _ (winVA (arm_ctxA F FB))); [intros a Ha; right; exact Ha| exact P]. Qed.

   
  Lemma hset_openSA : forall F RNG (d : DS) s m c (slot : N) z ds n,
    actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    VAT psegsAS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ mem_inv psegsAS m
    /\ 0 < V_A F /\ V_A F + SA_V_SIZE <= 2^47 /\ V_A F mod 8 = 0 /\ amem_rng (V_A F) SA_V_SIZE
    /\ ExecF.rng RNG (V_A F) SA_V_SIZE /\ ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) SA_V_SIZE))
    /\ 0 < nthN slot (pws c) 0 < 2^64 /\ 0 <= n < 2^64
    /\ hset_findA (mv_h c) 0 16 (nthN slot (pws c) 0) = Some (Z.of_N slot)
    /\ nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (3, nthN slot (pws c) 0, n).
  Proof.
    intros F RNG d s m c slot z ds n AOK FP MO SL NTH.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ & M_ASTR).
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
        assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SLn : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadLemA.VAT_lengthsA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP HbL) as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SLn; unfold Prelim.zlength in *; lia. }
     
    pose proof (hs_rel_length hp (d_h d) (mv_h c) HSR) as LM.
    assert (SNL : (N.to_nat slot < 16)%nat) by lia.
    assert (SNM : (N.to_nat slot < length (mv_h c))%nat) by (rewrite <- LM, WHL; exact SNL).
    assert (ZN : Z.to_nat (Z.of_N slot) = N.to_nat slot) by lia.
    pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; exact SNL)) as HRS.
    pose proof NTH as NTH0. rewrite nthN_nth in NTH. rewrite NTH in HRS.
    destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n0] eqn:EC. cbn in HRS. destruct HRS as (HK & HPP & PR & HN).
    assert (PV : nthN slot (pws c) 0 = p) by (rewrite (pws_nthN_hppHS c slot SNM), EC; reflexivity).
    assert (K3 : k = 3) by (rewrite HK; reflexivity).
    assert (ESN : nth_error (mv_h c) (N.to_nat slot) = Some (3, p, n))
      by (rewrite (nth_error_nth' (mv_h c) hzero SNM), EC, K3, HN; reflexivity).
    assert (NR : 0 <= n < 2^64).
    { pose proof (proj1 (Forall_forall _ _) WH _ (nth_In (d_h d) h_empty ltac:(rewrite WHL; exact SNL))) as (_ & X).
      rewrite NTH in X. cbn in X. exact X. }
     
    assert (FIND : hset_findA (mv_h c) 0 16 p = Some (Z.of_N slot)).
    { apply (hset_findA_firstHS (mv_h c) 16 0 (Z.of_N slot) p n); [lia| lia| | rewrite ZN; exact ESN].
      intros j Hj.
      assert (JL : (Z.to_nat j < 16)%nat) by lia.
      assert (JM : (Z.to_nat j < length (mv_h c))%nat) by (rewrite <- LM, WHL; exact JL).
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat j) h_empty hzero HSR ltac:(rewrite WHL; exact JL)) as HRJ.
      rewrite (nth_error_nth' (mv_h c) hzero JM).
      destruct (nth (Z.to_nat j) (mv_h c) hzero) as [[kj pj] nj] eqn:EJ. exists kj, pj, nj. split; [reflexivity|].
      intros (KJ & PJ). cbn in HRJ. destruct HRJ as (HKJ & _ & _ & _).
      assert (EJIN : In (nth (Z.to_nat j) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite WHL; exact JL).
      pose proof (LR_KINDS m d (pws c) LA LBL _ LR EJIN) as (KD & _).
      assert (EJK : h_kind (nth (Z.to_nat j) (d_h d) h_empty) = KDEF) by (rewrite <- HKJ, KJ; reflexivity).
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
    unfold SA_V_SIZE in *.
    split; [exact V|]. split; [exact WFC|]. split; [exact SZV|]. split; [exact MI|].
    split; [clear - VIM; lia|].
    split; [clear - VAB AB47; lia|].
    split; [unfold V_A, SA_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [exact VR|]. split; [exact RVV|]. split; [exact RVS|].
    split; [pose proof (LR_HP_NZ _ _ HPP); lia|]. split; [exact NR|].
    split; [exact FIND| rewrite ZN; exact ESN].
  Qed.

   
  Lemma hset_close_genSA : forall F RNG (d : DS) s m c (slot : N) z ds n n' m1,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n' < 2^64 ->
    (forall LA LBL, librep m d (pws c) LA LBL -> librep m (def_slot_setHS d slot z ds n') (pws c) LA LBL) ->
    munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m1 -> wmono psegsAS m m1 ->
    mem_inv psegsAS m1 ->
    VAT psegsAS m1 (V_A F) (hsc_HS slot (nthN slot (pws c) 0) n' c) ->
    MemInvAc librep hp AI F RNG (def_slot_setHS d slot z ds n') s m1 (hsc_HS slot (nthN slot (pws c) 0) n' c)
    /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d s m c slot z ds n n' m1 AOK MO SL NTH NR' LRN MU WM MI1 V1.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ & M_ASTR).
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
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in VK0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ VK0) as (VL1 & VL2 & VL3 & VL4).
    unfold SA_V_OFF, SA_V_SIZE in VSZ.
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.
    assert (VLO : V_A F + 648 <= ac_lo F) by (clear - VOFF VSZ VL3 ALO; lia).
     
    set (W := [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)]) in *.
    assert (WA : warmA F W []).
    { unfold W. apply warmA_cons_V; [lia| unfold SA_V_SIZE; lia| apply warmA_nil]. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HL1 : ac_lo F + 4096 <= ac_sp F - 16) by (unfold ARM_STACK_A in LOS; clear - LOS; lia).
    assert (HW : win_vs F (ac_sp F - 16) W).
    { unfold W, win_vs. apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil]. }
    assert (HA : win_amem W).
    { eapply win_vs_amem; [exact HW| exact VR| unfold HIGHMEM_LO; clear - HL1 ALO AL; lia| clear - SPAB AB47; lia]. }
    assert (DJ : forall a k0, (a + k0 <= V_A F \/ V_A F + SA_V_SIZE <= a) -> disjoint_from W a k0).
    { intros a k0 H. unfold W. cbn [disjoint_from]. unfold SA_V_SIZE in H. split; [lia| exact I]. }
    assert (DJI : forall a k0, a + k0 <= V_A F -> disjoint_from W a k0) by (intros a k0 H; apply DJ; left; exact H).
     
    assert (ST' : stk psegsAS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STK| exact MU| exact WM|]. apply DJ. right. unfold SA_V_SIZE; lia. }
    assert (SO' : stdout_file m1 (psa_so s)).
    { eapply ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; clear - VIM; lia. }
    assert (SZS0' : stk_shz0 psegsAS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZS0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; clear - LOS ALO AL SPAB AB47; lia. }
    assert (SCR' : scratch_okA m1 d1 LA).
    { eapply scratch_okA_munchD; [exact SCR| exact DKT| exact MU| apply DJI; clear - VIM; lia ..|].
      intros b Hb. assert (HbL' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL') as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL') as (_ & _ & BR).
      apply DJ. unfold SA_V_SIZE in *. clear - VB BR ALO. lia. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m1 (zt_sys (d_t d1))).
    { unfold d1, def_slot_setHS. rewrite DKT. eapply sys_cells_imgSA; [exact M_SYS| exact MU|]. apply DJI. clear - VIM; lia. }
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
    - exact (REFRAME F RNG d d1 s s m m1 W [] c c1 LA LBL errv MO AOK LR' MU WM WA SI MI1 ST' SO' eq_refl SZS0' SCR' V1
               REL' WF' CKA DKA DKT DKB DKP DKC DKS32 DKAN SYS' SB' GZ').
    - exact (presF_armA AI F RNG s LA LBL m m1 W [] HP AOK MU WM WA SI).
  Qed.

   
  Lemma hset_clear_closeSA : forall F RNG (d : DS) s m c (slot : N) z ds n m1,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.INIT_STATE
     \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.GZIP_STATE) ->
    munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m1 -> wmono psegsAS m m1 ->
    mem_inv psegsAS m1 ->
    VAT psegsAS m1 (V_A F) (hsc_HS slot (nthN slot (pws c) 0) (Z.land n (Z.lnot DEFU)) c) ->
    MemInvAc librep hp AI F RNG (def_slot_setHS d slot z ds (Z.land n (Z.lnot DEFU))) s m1
      (hsc_HS slot (nthN slot (pws c) 0) (Z.land n (Z.lnot DEFU)) c)
    /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d s m c slot z ds n m1 AOK MO SL NTH NR STS MU WM MI1 V1.
    assert (N'R : 0 <= Z.land n (Z.lnot DEFU) < 2^64).
    { change (Z.lnot DEFU) with (-257).
      assert (E : Z.land n (-257) = Z.land n (-257) mod 2^64).
      { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
        rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
      rewrite E. apply Z.mod_pos_bound. lia. }
    eapply hset_close_genSA; [exact AOK| exact MO| exact SL| exact NTH| exact N'R| | exact MU| exact WM| exact MI1| exact V1].
    intros LA LBL LR. exact (LR_DEF_HN_CLEAR m d (pws c) LA LBL slot z ds n LR SL NTH NR STS).
  Qed.

   
  Lemma hset_set_closeSA : forall F RNG (d : DS) s m c (slot : N) z ds n m1,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := KDEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    0 <= Z.lor n DEFU < 2^64 ->
    munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m1 -> wmono psegsAS m m1 ->
    mem_inv psegsAS m1 ->
    VAT psegsAS m1 (V_A F) (hsc_HS slot (nthN slot (pws c) 0) (Z.lor n DEFU) c) ->
    MemInvAc librep hp AI F RNG (def_slot_setHS d slot z ds (Z.lor n DEFU)) s m1
      (hsc_HS slot (nthN slot (pws c) 0) (Z.lor n DEFU) c)
    /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d s m c slot z ds n m1 AOK MO SL NTH N'R MU WM MI1 V1.
    eapply hset_close_genSA; [exact AOK| exact MO| exact SL| exact NTH| exact N'R| | exact MU| exact WM| exact MI1| exact V1].
    intros LA LBL LR. exact (LR_DEF_HN_SET m d (pws c) LA LBL slot z ds n LR SL NTH).
  Qed.
End ArmHsetSA.
