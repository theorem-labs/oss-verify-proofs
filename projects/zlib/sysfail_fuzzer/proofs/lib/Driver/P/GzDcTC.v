(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun GzReadRunPf
  GzReadFuelSPf GzBoundS StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS GzZrC0 GzZrC1 GzZrC1b GzZrC5
  GzOpenS SchedRepS ArmStmtS RDriver_iface TrampSysStmt GzReadP GzReadPW2 GzReadPW2C GzDcC GzDcL0 GzDcL GzDcL3 GzDcL4
  GzDcE GzDcV GzDcVH GzDcX GzDcK GzDcT0 GzDcT1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcRG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation DEFC := GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma heap_narrow : forall (d : DS) (LBL LBx : list block) g,
  gz_in_heap (Lof d LBL) g (LBx ++ LBL) -> gz_in_heap (Lof d LBL) g LBL.
Proof.
  intros d LBL LBx g (ND & HIN & HID). split; [exact ND| split; [| exact HID]].
  intros b Hb. destruct (HIN b Hb) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)].
Qed.

 
Lemma out_cells : forall (m : mem) L p g bo oo k,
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
  apply GzDeflBridgeP.rw_cells_split_d in HWB as (_ & HWB2).
  apply GzDeflBridgeP.rw_cells_split_d in HWB2 as (_ & WHOLE).
  replace (blk_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])
           + Z.of_nat (cells_size [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))])) with (blk_addr k) in WHOLE
    by (cbn; lia).
  split; [| split; [exact LO| lia]].
  exists j2. replace (Z.to_nat (2 * gz_size g)) with (length oo - Z.to_nat 0)%nat by lia. exact WHOLE.
Qed.

Section DcTopC.
  Context {rc : runConstT}.
  Variables (Dz GZERROR_STACK_S GZAVAIL_DEPTH_S : Z).
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.
  Hypothesis GZERR :
    @GzOpenS.gz_error_spec_s_stmtD rc PS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok (fun _ _ => True)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr AddrPS.f_gz_error LibBlkMap.bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GZERROR_STACK_S.
  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis GZAVAIL_K : GzReadPW2C.gz_avail_stmtPW2 (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
    GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
    GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
    GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_avail
    GZAVAIL_DEPTH_S.
  Hypothesis HDI : 0 <= ZiStmtDP.ZI_STACK_P /\ ZiStmtDP.ZI_STACK_P + 96 <= Dz.
  Hypothesis INFQ : ZiStmtZcEQ.inflate_stmtP_zcQ.
  Hypothesis INFLRUN : GzDcC.INFLRUN_stmt.

  Theorem gz_decomp_out_topP :
    GzReadPW2C.gz_decomp_out_stmtPW2 (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_decomp Dz.
  Proof.
    intros p g a1 a2 f Hf.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HARGS PRE REP HEAP HP DP XP _ _.
    destruct HARGS as (Ea0 & _ & _).
    destruct HP as ((RH & HV) & HG & WQ & UI & MO & RWB & LOW & SUM).
    destruct DP as (F2 & SW & ER).
    destruct XP as (bo & oo & k & EO & EK & CN & CA).
    assert (HDz : 96 <= Dz) by lia.
    assert (PRE0 : GzZrC0.ZCPRE Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B) by exact PRE.
    pose proof PRE as PRE'.
    destruct PRE' as [(RHP & LR & ND & RA & HSPB & SYS & ERRP & SCH & HAT & BRK)
                      (Etp & S16 & Ra & F0 & B47 & PRL & LOC & S32 & A0 & AT & CF & IDS)].
    destruct (GzDcV.pre0_facts Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B PRE0)
      as (HATOP & Hlo & _ & HSP47).
    pose proof (GzDcV.spk_val Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B PRE0 HDz) as SPK.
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
              /\ (blk_addr kb + blk_size kb <= AddrPS.img_lo \/ AddrPS.img_hi + 4 <= blk_addr kb)).
    { intros b kb Hb Hk. destruct HEAP as (_ & HIN & _).
      destruct (HIN b Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
      pose proof (GzCallConcP.gzc_rheap_pos st _ m kb RHP Hk') as P1.
      destruct (GzCallConcP.gzc_rheap_below st _ m kb RHP Hk') as (B1 & B2 & B3).
      pose proof (GzDcVH.hhdr_img_c st _ m kb RHP Hk') as IMG.
      split; [exact Hk'|]. split; [exact P1|]. split; [exact B2|]. split; [exact B3| exact IMG]. }
     
    assert (HPB : 0 < p /\ p + 248 <= 2^47).
    { pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (_ & P1 & _ & B3 & _). lia. }
     
    assert (Hbo : In bo (gz_blks g)) by exact (GzDcV.out_in_blks g bo oo EO).
    destruct (BFX bo k Hbo EK) as (Hk & KP & _ & KB & KIMG).
    destruct (out_cells m (Lof d LBL) p g bo oo k REP (conj RH HV) EO EK SZP) as (_ & LOO & KSZ).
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
      pose proof (GzDcV.bmap_ids _ _ _ _ Ekb) as Hm. destruct IDS as (FI & _).
      apply in_map_iff in Hm as (x & Ex & Hx). rewrite Forall_forall in FI. rewrite <- Ex. exact (FI x Hx). }
    assert (HRELRO : forall m1 m2 : mem, GzCallConcP.gzc_prelro0 m1 ->
              (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcP.gzc_prelro0 m2).
    { intros m1' m2' H1 Hk' a Ha.
      unfold GzCallConcP.gzc_prelro0, ArmStmtS.prelro_cells0 in *.
      rewrite Hk'; [exact (H1 a Ha)|].
      unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
      unfold W. rewrite unsigned_lit by lia. unfold n. lia. }
     
    set (Q1 := GzDcK.QX m d LB LBL ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 W
                 (fun r L m' L' => GzDcK.XFO g bo r -> GzDcK.QO p g r L m' L')).
    refine (GzDcT0.post_by_run _ d st Q1 _ _ ar tr sr er lr RUN _ _).
    2:{  
      intros d1 st1 ms1 HQ _ _ _ ET.
      destruct HQ as (t0' & t1' & t2' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & EMS & CP & LK & HH & HQO).
      exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact EMS|].
      split.
      { apply (GzDcX.cpost_wid sp tp LB LBL _ _ lo m st1 d1 m' LBL' fc' B CP).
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
     
    apply (GzZrC5.zliftS_run_eq _ (GzDcL.dprog GzReadM.GzToOut f n ZIface.Z_OK [] g)).
    { cbv beta. unfold GzDcL.dprog. rewrite GzDcL0.ddecomp_eq. reflexivity. }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    replace a0 with (wz p) by (rewrite <- Ea0; apply Z_to_bv_bv_unsigned).
    apply (GzDcE.dentry Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g b0 n _ PRE0 HDz
             ltac:(unfold GzReadPW2.GZDECOMP_TICKS_W; lia) (proj1 HPB) (proj2 HPB) REP HEAP (GzDcV.rhinv_hasdef g RH)
             CN CA).
    intros m1 j MU WM MI1 FR1 PREk REP1 CN1 CA1.
    set (ra1 := wz (AddrPS.f_gz_decomp + 128)).
    assert (PRE1 : GzZrC0.ZCPRE (Dz - 96) 0 m1 st d LB LBL ra1 (wz (bv_unsigned sp + -96)) tp fc lo B).
    { apply PREk. unfold ra1. rewrite unsigned_lit by lia. vm_compute. reflexivity. }
     
    pose proof (GzDcK.kexit_out Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 j m1 b0 W GzDcRG.pout_off PRE0 HDz HPB MU WM bo oo k EO EK eq_refl ltac:(unfold GzBoundS.gz_lowU in LOW; lia)
                  ltac:(unfold GzBoundS.gz_sum in SUM; lia)
                  (fun a Ha => Ha)) as KEX.
     
    assert (OB1 : forall a, b0 <= a < b0 + n -> forall b kb, In b (gz_blks g) -> b <> gz_self g -> Lof d LBL b = Some kb ->
              blk_addr kb <= a < blk_addr kb + blk_size kb -> exists oo', gz_out g = Some (b, oo')).
    { intros a Ha b kb Hb Hns Ekb Hab.
      destruct (N.eq_dec b bo) as [->|Nb]; [exists oo; exact EO|].
      exfalso. destruct HEAP as (_ & _ & HID).
      destruct (BFX b kb Hb Ekb) as (Hkb & _).
      assert (Nid : blk_id kb <> blk_id k) by (intros Eid; exact (Nb (HID b bo kb k Hb Hbo Ekb EK Eid))).
      destruct (GzCallConcP.gzc_rheap_disj st _ m kb k RHP Hkb Hk Nid) as [D1|D1]; unfold b0, n in *; lia. }
    pose proof HEAP as (NDg & _ & _).
    assert (INV0 : GzDcV.INVC Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W GzDcRG.pout_off
                     m1 st d LBL fc g n []).
    { apply (GzDcV.inv_init Dz st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W HDz ra1 PRE1
               GzDcRG.pout_off n
               FR1 REP1 CN1 CA1 (heap_narrow d LBL LB g HEAP)).
      - destruct (out_cells m1 (Lof d LBL) p g bo oo k REP1 (conj RH HV) EO EK SZP) as (OC & _). exact OC.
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
        + rewrite Etp. intros HX. unfold GzCallP.gz_xsys in HX.
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS in HX.
          rewrite unsigned_lit in HX by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP; lia).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP, PAEF_BLOCK, PAEF_EXT in HX.
          unfold b0, n in *. lia.
      - intros a Ha. exact (GzDcV.ma_of_ob (Lof d LBL) g a (proj1 (NoDup_ListNoDup _) NDg) (OB1 a Ha)).
      - exact SZP.
      - rewrite HG. discriminate.
      - exact OB1.
      - unfold GzDcV.outf. split; [unfold n; lia|]. split; [unfold b0; lia|].
        split; [unfold GzDcRG.pout_off; unfold b0, n in *; lia|].
        split; [unfold b0, n in *; lia|]. split; [intros a Ha; exact Ha|].
        split.
        { intros a Ha. rewrite Etp.
          rewrite unsigned_lit by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP; lia).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP. unfold b0, n in *. lia. }
        split; [unfold n; lia|].
        intros a Ha. left. rewrite SPK. unfold b0, n in *. lia.
      - exact HV.
      - right. right. exists k. split; [exact Hk| unfold b0, n in *; lia]. }
     
    exact (GzDcT1.head_all Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 j m1 b0 W PRE0 HDz HPB ra1 PRE1 GzDcRG.pout_off HG0 GZERROR_STACK_S HDE GZERR GZAVAIL_DEPTH_S HDA
             GZAVAIL_K HDI (GzDcRG.infl_g_of_zcQ INFQ) GzDcRG.pout_off_w GzDcRG.pout_off_sub
             INFLRUN HRELRO (GzDcVH.hwdec_range b0 (b0 + n)) GzReadM.GzToOut (fun _ => Q1) KEX (DState.d_alloc_n d + 2) f n
             ZIface.Z_OK [] g m1 st d LBL fc ra t0 t1 t2 (wz p) a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV0
             (GzDcL3.loopok_entry f g d n RH MO RW HG SW F2 ltac:(unfold n; lia) Hf A0
                ltac:(unfold GzReadPW2.GZDECOMP_TICKS_W in AT; lia))).
  Qed.
End DcTopC.
