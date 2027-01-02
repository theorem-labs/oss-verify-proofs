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
  GzReadFuelSPf StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS GzZrC0 GzZrC1 GzZrC1b GzZrC5
  GzOpenS SchedRepS ArmStmtS GzReadP GzReadPW2 GzReadPW2C GzDcC GzDcL0 GzDcL GzDcL3 GzDcL4 GzDcE GzDcV GzDcVH GzDcX
  GzDcY GzDcK GzDcT0 GzDcT1 GzDcTC GzDcUB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcRG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DcTopU.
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
  Hypothesis INFQ : ZiStmtZcEQW.inflate_stmtP_zcQW.
  Hypothesis INFLRUN : GzDcC.INFLRUN_stmt.

  Theorem gz_decomp_user_topP :
    GzReadPW2.gz_decomp_user_stmtPW2 (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_decomp Dz.
  Proof.
    intros p g a1 a2 b n Hn0 Hn32 HnL f Hf.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HARGS PRE REP HEAP HP DP XP HW HC.
    destruct HARGS as (Ea0 & _ & _).
    destruct HP as ((RH & HV) & HG & WQ & UI & MO & RWB).
    destruct DP as (F2 & SW & ER).
    destruct XP as (CN & CA & (OUTJ & BPX) & TLS & HPRK).
    assert (HDz : 96 <= Dz) by lia.
    assert (PRE0 : GzZrC0.ZCPRE Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B) by exact PRE.
    pose proof PRE as PRE'.
    destruct PRE' as [(RHP & LR & ND & RA & HSPB & SYS & ERRP & SCH & HAT & BRK)
                      (Etp & S16 & Ra & F0 & B47 & PRL & LOC & S32 & A0 & AT & CF & IDS)].
    destruct (GzDcV.pre0_facts Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B PRE0)
      as (HATOP & Hlo & _ & HSP47).
    pose proof (GzDcV.spk_val Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B PRE0 HDz) as SPK.
    pose proof (@ATOP_lo rc) as AL.
    unfold GzReadM.GZ_RD_LEN_MAX in HnL.
     
    pose proof (GzReadRunPf.size_pos_gzip g RH HG) as SZP.
    assert (RW : GzReadRun.gz_rdW g) by exact (conj RWB (conj WQ UI)).
    destruct (GzDcL4.decomp_post_run GzReadM.GzToUser n g d f RH MO RW HG SW F2 ER ltac:(lia))
      as (ar & tr & sr & er & lr & RUN & F2r & SWr & ERr).
     
    destruct (GzDcUB.user_buf_facts Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp tp fc lo B b n PRE0 HDz Hn0 HW HC
                (fun a Ha => proj2 (BPX a Ha)) HPRK) as (BP0 & BB & BIMG & BRR).
     
    assert (BFX : forall b' kb, In b' (gz_blks g) -> Lof d LBL b' = Some kb ->
              In kb (LB ++ LBL) /\ 0 < blk_addr kb /\ 0 <= blk_size kb /\ blk_addr kb + blk_size kb <= ATOP).
    { intros b' kb Hb Hk. destruct HEAP as (_ & HIN & _).
      destruct (HIN b' Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
      pose proof (GzCallConcP.gzc_rheap_pos st _ m kb RHP Hk') as P1.
      destruct (GzCallConcP.gzc_rheap_below st _ m kb RHP Hk') as (B1 & B2 & B3).
      split; [exact Hk'|]. split; [exact P1|]. split; [exact B2| exact B3]. }
    assert (HPB : 0 < p /\ p + 248 <= 2^47).
    { pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (_ & P1 & _ & B3). lia. }
    assert (HG0 : forall b', In b' (gz_blks g) -> Z.of_N b' < DState.d_alloc_n d).
    { intros b' Hb. destruct HEAP as (_ & HIN & _). destruct (HIN b' Hb) as (kb & Ekb & _).
      pose proof (GzDcV.bmap_ids _ _ _ _ Ekb) as Hm. destruct IDS as (FI & _).
      apply in_map_iff in Hm as (x & Ex & Hx). rewrite Forall_forall in FI. rewrite <- Ex. exact (FI x Hx). }
     
    set (Q1 := fun h => GzDcK.QX m d LB LBL ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          (GzReadP.in_buf b n) (GzDcK.QU p g b h)).
    refine (GzDcT0.post_by_run _ d st (Q1 n) _ _ ar tr sr er lr RUN _ _).
    2:{  
      intros d1 st1 ms1 HQ _ _ _ ET.
      destruct HQ as (t0' & t1' & t2' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & EMS & CP & LK & HH & HQU).
      exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact EMS|]. split; [exact CP|]. split; [exact LK|]. split; [exact HH|].
      split.
      { unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2. rewrite ET.
        unfold DslZlibS.zt_set_errno, DslZlibS.zt_set_sys. cbn [DslZlibS.zt_sys DslZlibS.zt_errno].
        split; [exact F2r| split; [exact SWr| exact ERr]]. }
      exact HQU. }
     
    apply (GzZrC5.zliftS_run_eq _ (GzDcL.dprog GzReadM.GzToUser f n ZIface.Z_OK [] g)).
    { cbv beta. unfold GzDcL.dprog. rewrite GzDcL0.ddecomp_eq. reflexivity. }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    replace a0 with (wz p) by (rewrite <- Ea0; apply Z_to_bv_bv_unsigned).
    apply (GzDcE.dentry Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g b n _ PRE0 HDz
             ltac:(unfold GzReadPW2.GZDECOMP_TICKS_W; lia) (proj1 HPB) (proj2 HPB) REP HEAP (GzDcV.rhinv_hasdef g RH)
             CN CA).
    intros m1 j MU WM MI1 FR1 PREk REP1 CN1 CA1.
    set (ra1 := wz (AddrPS.f_gz_decomp + 128)).
    assert (PRE1 : GzZrC0.ZCPRE (Dz - 96) 0 m1 st d LB LBL ra1 (wz (bv_unsigned sp + -96)) tp fc lo B).
    { apply PREk. unfold ra1. rewrite unsigned_lit by lia. vm_compute. reflexivity. }
     
    pose proof (GzDcK.kexit_user Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 j m1 b (GzReadP.in_buf b n) GzDcRG.pout_rw PRE0 HDz HPB MU WM) as KEX.
     
    assert (OB1 : forall a, b <= a < b + n -> forall b' kb, In b' (gz_blks g) -> b' <> gz_self g -> Lof d LBL b' = Some kb ->
              blk_addr kb <= a < blk_addr kb + blk_size kb -> exists oo', gz_out g = Some (b', oo')).
    { intros a Ha b' kb Hb Hns Ekb Hab. exfalso. apply (proj1 (BPX a Ha)). right.
      exists b', kb. split; [exact Hb|]. split; [exact Hns|]. split; [exact Ekb| exact Hab]. }
    pose proof HEAP as (NDg & _ & _).
    assert (INV0 : GzDcV.INVC Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b (GzReadP.in_buf b n)
                     GzDcRG.pout_rw m1 st d LBL fc g n []).
    { apply (GzDcV.inv_init Dz st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b (GzReadP.in_buf b n)
               HDz ra1 PRE1 GzDcRG.pout_rw n FR1 REP1 CN1 CA1 (GzDcTC.heap_narrow d LBL LB g HEAP)).
      - destruct OUTJ as (junk & OC). exists junk.
        apply (GzDcY.cells_eq_on m m1 b _ OC). intros a Ha. cbn in Ha.
        assert (Hab : GzReadP.in_buf b n a) by (unfold GzReadP.in_buf; lia).
        destruct (HW a Hab) as (HW1 & HW2).
        apply MU. cbn [outside]. rewrite GzDcY.wa_u by lia. split; [lia| exact I].
      - intros a Ha Hp. apply (proj1 (BPX a Ha)). left. exact Hp.
      - lia.
      - lia.
      - lia.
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
        + destruct (HC a Ha) as [H|H]; [left; rewrite SPK; lia| right; exact H].
        + exact (proj2 (BPX a Ha)).
      - intros a Ha. exact (GzDcV.ma_of_ob (Lof d LBL) g a (proj1 (NoDup_ListNoDup _) NDg) (OB1 a Ha)).
      - exact SZP.
      - rewrite HG. discriminate.
      - exact OB1.
      - unfold GzDcV.outf. split; [lia|]. split; [exact BP0|]. split; [exact BIMG|]. split; [exact BB|].
        split; [intros a Ha; exact Ha|]. split; [exact TLS|]. split; [lia|].
        intros a Ha. destruct (HW a Ha) as ([H|H] & _); [left; rewrite SPK; lia| right; exact H].
      - exact HV.
      - rewrite SPK. exact BRR. }
     
    exact (GzDcT1.head_all Dz GzReadPW2.GZDECOMP_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 j m1 b (GzReadP.in_buf b n) PRE0 HDz HPB ra1 PRE1 GzDcRG.pout_rw HG0 GZERROR_STACK_S HDE GZERR
             GZAVAIL_DEPTH_S HDA GZAVAIL_K HDI (GzDcRG.infl_g_of_zcQW INFQ) GzDcRG.pout_rw_w GzDcRG.pout_rw_sub INFLRUN HPRK
             (GzDcVH.hwdec_inbuf b n) GzReadM.GzToUser Q1 KEX
             (DState.d_alloc_n d + 2) f n ZIface.Z_OK [] g m1 st d LBL fc ra t0 t1 t2 (wz p) a1' a2' a3 a4 a5 a6 a7 t3 t4 t5
             t6 F INV0
             (GzDcL3.loopok_entry f g d n RH MO RW HG SW F2 ltac:(lia) Hf A0
                ltac:(unfold GzReadPW2.GZDECOMP_TICKS_W in AT; lia))).
  Qed.
End DcTopU.
