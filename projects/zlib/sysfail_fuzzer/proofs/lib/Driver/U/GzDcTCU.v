(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_B MallocFacts_inv MallocFacts_inv2 MallocFacts_inv3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun GzReadRunPf
  GzReadFuelSPf GzBoundS StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzReadP GzReadPW2 ZliftSKitP ZliftSeqDP GzDcL0
  GzDcL4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS RMalloc_iface RMalloc_ifaceP GzRepsC GzOpenSU
  GzHandleSU GzReadSUW RDriver_iface ArmStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcLU GzDcL3U GzDcVU GzDcEU GzDcKU GzDcT1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DEFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma post_by_runU : forall {A} (M : GH -> ZIface.SM ZHooksS.zgS A) (d : DS) (st : PState)
    (Q1 Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state)
    (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev),
  M (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)
  = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st Q1 ms ->
  (forall (d1 : DS) (st1 : PState) (ms1 : machine_state), Q1 (a1, d1) st1 ms1 ->
     DState.d_alloc_n d1 = t1 -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) s1) e1 ->
     Q (a1, d1) st1 ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st Q ms.
Proof.
  intros A M d st Q1 Q ms a1 t1 s1 e1 l1 RUN W K.
  apply (GzErrorNullU.zliftS_run_eq M (fun hk => ZIface.sbind (M hk) (fun a => (fun (a : A) (_ : GH) => ZIface.sret a) a hk))).
  { cbv beta. unfold ZIface.sbind. rewrite RUN. reflexivity. }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS A A ZHooksD.G0 M (fun (a : A) (_ : GH) => ZIface.sret a) d
           a1 t1 s1 e1 l1 a1 t1 s1 e1 [] st Q1 Q ms RUN).
  - intros l. reflexivity.
  - exact W.
  - intros d1 st1 ms1 HQ Ea Es Ec Et _.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS A ZHooksD.G0 a1 d1 st1 Q ms1)).
    apply implM_ret. apply evt_done. exact (K d1 st1 ms1 HQ Ea Es Ec Et).
Qed.

 
Lemma heap_narrowD : forall (d : DS) (LBL LBx : list block) g,
  gz_in_heap (Lof d LBL) g (LBx ++ LBL) -> gz_in_heap (Lof d LBL) g LBL.
Proof.
  intros d LBL LBx g (ND & HIN & HID). split; [exact ND| split; [| exact HID]].
  intros b Hb. destruct (HIN b Hb) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)].
Qed.

 
Lemma out_cellsU : forall (m : mem) L p g bo oo k,
  gzrep PS DEFC INFC m L p g -> GzReadM.gz_rinv g -> gz_out g = Some (bo, oo) -> L bo = Some k -> 0 < gz_size g ->
  (exists junk, rw_cells PS m (blk_addr k) [CB (Z.to_nat (2 * gz_size g)) junk])
  /\ Z.of_nat (length oo) = 2 * gz_size g /\ 2 * gz_size g <= blk_size k.
Proof.
  intros m L p g bo oo k REP (RH & HV) EO EK SZ.
  destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                   BI & Hc & L1 & L2 & L3 & L4 & RG & RS & BF & MD & AP).
  assert (LO : Z.of_nat (length oo) = 2 * gz_size g).
  { pose proof RH as (_ & _ & R3 & _).
    destruct R3 as [(_ & _ & EN) | (_ & bi & ii & bo' & oo' & _ & _ & EO' & LO)].
    - rewrite EO in EN. discriminate EN.
    - rewrite EO in EO'. injection EO' as <- <-. exact LO. }
  assert (RD : (gz_mode g =? GZ_READ) = true) by (destruct RH as (M & _); rewrite M; apply Z.eqb_refl).
  assert (BUFT : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
  destruct RS as (RP & RC & RM & RB & RSt).
  destruct (RB BUFT) as (_ & HO).
  rewrite EO in HO. destruct HO as ((k' & Ek' & Ea' & Hks') & _ & _ & j1 & j2 & HWB).
  rewrite EK in Ek'. injection Ek' as <-. subst oa.
  assert (OLg : gz_out_live g = (0, 0)) by (unfold gz_out_live; rewrite RD, HV; reflexivity).
  rewrite OLg in HWB. cbn [fst snd] in HWB.
  change [CB (Z.to_nat 0) j1; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0)); CB (length oo - Z.to_nat 0) j2]
    with ([CB (Z.to_nat 0) j1] ++ [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))] ++ [CB (length oo - Z.to_nat 0) j2])
    in HWB.
  apply GzDcVU.rw_cells_split_g in HWB as (_ & HWB2).
  apply GzDcVU.rw_cells_split_g in HWB2 as (_ & WHOLE).
  replace (blk_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])
           + Z.of_nat (cells_size [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))])) with (blk_addr k) in WHOLE
    by (cbn; lia).
  split; [| split; [exact LO| lia]].
  exists j2. replace (Z.to_nat (2 * gz_size g)) with (length oo - Z.to_nat 0)%nat by lia. exact WHOLE.
Qed.

 
Lemma hwdec_rangeU : forall x y : Z, forall a : Z, {x <= a < y} + {~ (x <= a < y)}.
Proof.
  intros x y a.
  destruct (Z_le_dec x a) as [H1|H1].
  - destruct (Z_lt_dec a y) as [H2|H2].
    + left. split; assumption.
    + right. intros (_ & H). exact (H2 H).
  - right. intros (H & _). exact (H1 H).
Defined.

Section HdrImgU.
  Context {rc : runConstT}.
   
  Lemma hhdr_img_cU : forall s (LBx : list block) (m : mem) (k : block),
    RHEAPP s LBx m -> In k LBx ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi + 4 <= blk_addr k.
  Proof using.
    intros s LBx m b (st & LB0 & HP & STR & MR & (BLK & AR)) HIN.
    assert (IN0 : In b LB0)
      by (eapply Permutation.Permutation_in; [apply Permutation.Permutation_sym; exact HP| exact HIN]).
    destruct (MallocFacts_inv.areach_inv _ st LB0 AR) as (L & LS & BL & INV & _ & _ & _ & CR).
    pose proof (MallocFacts_inv3.LB_blk_clear _ st L BL LS INV LB0 CR) as BCL.
    pose proof (MallocFacts_B.bc_region _ _ _ (proj1 (List.Forall_forall _ _) BCL b IN0))
      as (r & Hr & Kr & LO & HI & A16 & UNK).
    destruct (RMalloc_ifaceP.rblock_inside st LB0 m b (MallocFacts_inv2.areach_facts_proof _ _ AR) MR IN0)
      as (r2 & g2 & idx2 & Hr2 & _ & _ & LOB & HIB & _ & R4096 & RA & RIMG).
    rewrite Hr in Hr2. injection Hr2 as E2. subst r2.
    destruct RIMG as [I|I]; [left; lia| right; lia].
  Qed.
End HdrImgU.

Section DcTopCU.
  Context {rc : runConstT}.
  #[local] Abbreviation ZCPREU := (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                     GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
                                     GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).
  Variables (Dz GZERROR_STACK_S GZAVAIL_DEPTH_S : Z).
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.
  Hypothesis GZERR :
    @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (fun _ _ => True) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU AddrUS.f_gz_error
      GzCallConcU.gzc_bmapU DEFC INFC GZERROR_STACK_S.
  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis GZAVAIL_K : @GzReadSUW.gz_avail_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU DEFC INFC
    GZAVAIL_DEPTH_S.
  Hypothesis HDI : 0 <= ZiStmtDU.ZI_STACK_U /\ ZiStmtDU.ZI_STACK_U + 96 <= Dz.
  Hypothesis INFQ : ZiStmtZcEQU.inflate_stmtU_zcQ.

  Theorem gz_decomp_out_topU :
    @GzReadSUW.gz_decomp_out_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU DEFC INFC Dz.
  Proof using HDE GZERR HDA GZAVAIL_K HDI INFQ.
    intros p g a1 a2 f Hf.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HARGS PRE REP HEAP HP DP XP _ _.
    destruct HARGS as (Ea0 & _ & _).
    destruct HP as (PTR & (RH & HV) & HG & WQ & UI & MO & RWB & LOW & SUM).
    destruct PTR as (HP0 & HP8).
    destruct DP as (F2 & SW & ER).
    destruct XP as (EAL & bo & oo & k & EO & EK & CN & CA).
    assert (HDz : 96 <= Dz) by lia.
    assert (PRE0 : ZCPREU Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B) by exact PRE.
    pose proof PRE as PRE'.
    destruct PRE' as [(RHP & LR & ND & RA & HSPB & SYS & ERRP & SCH & HAT & BRK)
                      (Etp & S16 & Ra & F0 & B47 & PRL & LOC & S32 & A0 & AT & CF & IDS)].
    destruct (@GzDcVU.pre0_facts rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0)
      as (HATOP & Hlo & _ & HSP47).
    pose proof (@GzDcVU.spk_val rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0 HDz) as SPK.
    pose proof (@ATOP_lo rc) as AL.
     
    pose proof (GzReadRunPf.size_pos_gzip g RH HG) as SZP.
    pose proof (GzReadFuelSPf.size_bound g RH) as SZB. unfold GzReadM.GZ_RD_BUF_MAX in SZB.
    assert (RW : GzReadRun.gz_rdW g) by exact (conj RWB (conj WQ UI)).
    set (n := 2 * gz_size g).
    destruct (GzDcL4.decomp_post_run GzReadM.GzToOut n g d f RH MO RW HG SW F2 ER ltac:(unfold n; lia))
      as (ar & tr & sr & er & lr & RUN & F2r & SWr & ERr).
    destruct (GzDcL4.decomp_out_xf g d f ar _ RH MO RW HG SW RUN) as (BYr & (EPr & ESr) & ESZr & EOr & _).
     
    assert (BFX : forall b kb, In b (gz_blks g) -> Lof d LBL b = Some kb ->
              In kb (LB ++ LBL) /\ 0 < blk_addr kb /\ 0 <= blk_size kb /\ blk_addr kb + blk_size kb <= ATOP
              /\ (blk_addr kb + blk_size kb <= AddrUS.img_lo \/ AddrUS.img_hi + 4 <= blk_addr kb)).
    { intros b kb Hb Hk. destruct HEAP as (_ & HIN & _).
      destruct (HIN b Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
      pose proof (GzCallConcU.gzc_rheap_posU st _ m kb RHP Hk') as P1.
      destruct (GzCallConcU.gzc_rheap_belowU st _ m kb RHP Hk') as (B1 & B2 & B3).
      pose proof (hhdr_img_cU st _ m kb RHP Hk') as IMG.
      split; [exact Hk'|]. split; [exact P1|]. split; [exact B2|]. split; [exact B3| exact IMG]. }
     
    assert (HPB : 0 < p /\ p + 248 <= 2^47).
    { pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (_ & P1 & _ & B3 & _). lia. }
     
    assert (Hbo : In bo (gz_blks g)) by exact (GzDcVU.out_in_blks g bo oo EO).
    destruct (BFX bo k Hbo EK) as (Hk & KP & _ & KB & KIMG).
    destruct (out_cellsU m (Lof d LBL) p g bo oo k REP (conj RH HV) EO EK SZP) as (_ & LOO & KSZ).
    assert (Hown : In bo (gz_owned g)).
    { unfold gz_owned, gz_blks. rewrite EO. cbn. right. apply in_or_app. right. apply in_eq. }
    assert (Nself : bo <> gz_self g).
    { intros Es. pose proof HEAP as (NDs & _ & _).
      assert (EBk : gz_blks g = gz_self g :: gz_owned g) by reflexivity.
      rewrite EBk in NDs. inversion NDs as [|x l NI _]. apply NI. rewrite <- Es. apply list_elem_of_In. exact Hown. }
    set (b0 := blk_addr k) in *.
    set (W := fun a => b0 <= a < b0 + n).
    assert (HG0 : forall b, In b (gz_blks g) -> Z.of_N b < DState.d_alloc_n d).
    { intros b Hb. destruct HEAP as (_ & HIN & _). destruct (HIN b Hb) as (kb & Ekb & _).
      pose proof (GzDcVU.bmap_ids _ _ _ _ Ekb) as Hm. destruct IDS as (FI & _).
      apply in_map_iff in Hm as (x & Ex & Hx). rewrite Forall_forall in FI. rewrite <- Ex. exact (FI x Hx). }
    assert (HRELRO : forall m1 m2 : mem, GzCallConcU.gzc_prelro0U m1 ->
              (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcU.gzc_prelro0U m2).
    { intros m1' m2' H1 Hk' a Ha.
      unfold ArmStmtSU.prelro_cells0 in *.
      rewrite Hk'; [exact (H1 a Ha)|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI in Ha.
      unfold W. rewrite unsigned_lit by lia. unfold n. lia. }
     
    set (Q1 := GzDcKU.QXU m d LB LBL ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 W
                 (fun r L m' L' => GzDcKU.XFOU g bo r -> GzDcKU.QOU p g r L m' L')).
    refine (post_by_runU _ d st Q1 _ _ ar tr sr er lr RUN _ _).
    2:{  
      intros d1 st1 ms1 HQ _ _ _ ET.
      destruct HQ as (t0' & t1' & t2' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & EMS & CP & LK & HH & HQO).
      exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact EMS|].
      split.
      { apply (@GzDcVU.cpost_widen rc LB lo B sp tp LBL _ _ m st1 d1 m' LBL' fc' CP).
        intros a [Ha|Ha]; [left; exact Ha|]. left. right.
        exists bo, k. split; [exact Hbo|]. split; [exact Nself|].
        split; [exact EK|]. unfold W, n in Ha. lia. }
      split; [exact LK|]. split; [exact HH|].
      split.
      { unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2. rewrite ET.
        unfold DslZlibS.zt_set_errno, DslZlibS.zt_set_sys. cbn [DslZlibS.zt_sys DslZlibS.zt_errno].
        split; [exact F2r| split; [exact SWr| exact ERr]]. }
      apply HQO. split; [exact BYr|]. split; [split; [exact EPr| exact ESr]|]. split; [exact ESZr|].
      exact (EOr bo oo EO). }
     
    apply (GzErrorNullU.zliftS_run_eq _ (GzDcLU.dprog GzReadM.GzToOut f n ZIface.Z_OK [] g)).
    { cbv beta. unfold GzDcLU.dprog. rewrite GzDcL0.ddecomp_eq. reflexivity. }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    replace a0 with (wz p) by (rewrite <- Ea0; apply Z_to_bv_bv_unsigned).
    assert (HCA : -2^31 <= n < 2^31) by (unfold n; lia).
    apply (@GzDcEU.dentryU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
             GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
             GzCallConcU.gzc_bmapU DEFC INFC GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU
             GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
             GzCallConcU.gzc_prelro_frameU GzRpresLawsU.gz_tls_belowU GzReadFrameHU.grfh_def_heap_frame_ok
             GzReadFrameHU.grfh_inf_heap_frame_ok
             Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g n _ PRE0 HDz
             ltac:(unfold GzReadSUW.GZDECOMP_TICKS_WU; lia) (proj1 HPB) HP8 (proj2 HPB) REP HEAP HCA CA).
    intros m1 j MU WM MI1 STK FR1 PREk REP1 CA1.
     
    assert (CN1 : rw_cells PS m1 (p + 160) [C8 (wz b0)]).
    { apply (GzStateP.rw_cells_agree PS m m1 _ _ CN WM).
      intros a Ha. cbn [cells_size csize] in Ha.
      pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (Hks' & _ & _ & _ & _).
      assert (IBa : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists ks; split; [exact Hks'| lia]).
      pose proof (@GzDcVU.heap_below rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0 HDz st
                    (LB ++ LBL) m a RHP IBa) as HBL.
      apply MU. cbn [Frame.outside]. split; [| exact I].
      rewrite (GzDcVU.wa_val a ltac:(lia)). rewrite SPK in HBL. lia. }
    set (ra1 := wz (AddrUS.f_gz_decomp + 128)).
    assert (PRE1 : ZCPREU (Dz - 96) 0 m1 st d LB LBL ra1 (wz (bv_unsigned sp + -96)) tp fc lo B).
    { apply PREk. unfold ra1. rewrite unsigned_lit by lia. vm_compute. reflexivity. }
     
    pose proof (@GzDcKU.kexit_outU rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4
                  s5 s6 s7 s8 s9 s10 s11 j m1 b0 W GzDcRGU.pout_offU PRE0 HDz HPB MU WM bo oo k EO EK eq_refl
                  ltac:(unfold GzBoundS.gz_lowU in LOW; lia) ltac:(unfold GzBoundS.gz_sum in SUM; lia)
                  (fun a Ha => Ha)) as KEX.
     
    assert (OB1 : forall a, b0 <= a < b0 + n -> forall b kb, In b (gz_blks g) -> b <> gz_self g -> Lof d LBL b = Some kb ->
              blk_addr kb <= a < blk_addr kb + blk_size kb -> exists oo', gz_out g = Some (b, oo')).
    { intros a Ha b kb Hb Hns Ekb Hab.
      destruct (N.eq_dec b bo) as [->|Nb]; [exists oo; exact EO|].
      exfalso. destruct HEAP as (_ & _ & HID).
      destruct (BFX b kb Hb Ekb) as (Hkb & _).
      assert (Nid : blk_id kb <> blk_id k) by (intros Eid; exact (Nb (HID b bo kb k Hb Hbo Ekb EK Eid))).
      destruct (GzCallConcU.gzc_rheap_disjU st _ m kb k RHP Hkb Hk Nid) as [D1|D1]; unfold b0, n in *; lia. }
    pose proof HEAP as (NDg & _ & _).
    assert (INV0 : @GzDcVU.INVC rc Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W GzDcRGU.pout_offU
                     m1 st d LBL fc g n []).
    { eapply (GzDcVU.inv_init); [exact PRE0 | exact HDz | exact HPB | exact PRE1 | exact FR1 | exact REP1 | exact CN1
              | exact CA1 | exact (heap_narrowD d LBL LB g HEAP) | ..].
      - destruct (out_cellsU m1 (Lof d LBL) p g bo oo k REP1 (conj RH HV) EO EK SZP) as (OC & _). exact OC.
      - intros a Ha Hp.
        pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AP).
        destruct (AP bo k Hown EK) as [D1|D1]; unfold b0, n in *; lia.
      - unfold n; lia.
      - unfold b0; lia.
      - unfold b0, n; lia.
      - exact RH.
      - pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                          _ & _ & _ & _ & _ & _ & RG & _).
        unfold gz_ranges, gz_s32 in RG. tauto.
      - exact WQ.
      - exact UI.
      - exact MO.
      - exact RWB.
      - exact SW.
      - intros a Ha. split.
        + right. right. exists k. split; [exact Hk| unfold b0, n in *; lia].
        + intros HX. rewrite Etp in HX.
          assert (IBa : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists k; split; [exact Hk| unfold b0, n in *; lia]).
          exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a RHP IBa HX).
      - intros a Ha. exact (GzDcVU.ma_of_ob (Lof d LBL) g a (proj1 (NoDup_ListNoDup _) NDg) (OB1 a Ha)).
      - exact SZP.
      - rewrite HG. discriminate.
      - exact OB1.
      - unfold GzDcVU.outf. split; [unfold n; lia|]. split; [unfold b0; lia|].
        split; [unfold GzDcRGU.pout_offU; unfold b0, n in *; lia|].
        split; [unfold b0, n in *; lia|]. split; [intros a Ha; exact Ha|].
        split.
        { intros a Ha. rewrite Etp.
          rewrite unsigned_lit by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP; lia).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP. unfold b0, n in *. lia. }
        split; [unfold n; lia|].
        intros a Ha. left. rewrite SPK. unfold b0, n in *. lia.
      - exact HV.
      - right. right. exists k. split; [exact Hk| unfold b0, n in *; lia]. }
     
    apply evt_done.
    exact (@GzDcT1U.head_allU rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5
             s6 s7 s8 s9 j m1 b0 W PRE0 HDz HPB ra1 PRE1 GzDcRGU.pout_offU HG0 s10 s11 GZERROR_STACK_S HDE GZERR
             GZAVAIL_DEPTH_S HDA HP8 GZAVAIL_K HDI (GzDcRGU.infl_g_of_zcQU INFQ) GzDcRGU.pout_offU_w
             GzDcRGU.pout_offU_sub HRELRO (hwdec_rangeU b0 (b0 + n)) hhdr_img_cU GzReadM.GzToOut (fun _ => Q1) KEX
             (DState.d_alloc_n d + 2) f n ZIface.Z_OK [] g m1 st d LBL fc ra t0 t1 t2 (wz 0) a1' a2' a3 a4 a5 a6 a7
             t3 t4 t5 t6 F INV0
             (GzDcL3U.loopok_entry f g d n RH MO RW HG SW F2 ltac:(unfold n; lia) Hf A0
                ltac:(unfold GzReadSUW.GZDECOMP_TICKS_WU in AT; lia))).
  Qed.
End DcTopCU.
