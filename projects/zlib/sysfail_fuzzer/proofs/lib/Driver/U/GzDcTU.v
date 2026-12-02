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
  StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzReadP GzReadPW2 GzDcL0 GzDcL4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS RMalloc_iface GzRepsC GzOpenSU GzHandleSU
  GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcLU GzDcL3U GzDcVU GzDcEU GzDcKU GzDcT1U GzDcYU GzDcTCU GzDcUBU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRGU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DEFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DcTopUserU.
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
  Hypothesis INFQ : ZiStmtZcEQWU.inflate_stmtU_zcQW.

  Theorem gz_decomp_user_topU :
    @GzReadSUW.gz_decomp_user_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU DEFC INFC Dz.
  Proof using GZAVAIL_K GZERR HDA HDE HDI INFQ.
    intros p g a1 a2 b n Hn0 Hn32 HnL f Hf.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HARGS PRE REP HEAP HP DP XP HW HC.
    destruct HARGS as (Ea0 & _ & _).
    destruct HP as (PTR & (RH & HV) & HG & WQ & UI & MO & RWB).
    destruct PTR as (HP0 & HP8).
    destruct DP as (F2 & SW & ER).
    destruct XP as (Bpos & EAL & CN & CA & (OUTJ & BPX) & TLS & HPRK).
    assert (HDz : 96 <= Dz) by lia.
    assert (PRE0 : ZCPREU Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B) by exact PRE.
    pose proof PRE as PRE'.
    destruct PRE' as [(RHP & LR & ND & RA & HSPB & SYS & ERRP & SCH & HAT & BRK)
                      (Etp & S16 & Ra & F0 & B47 & PRL & LOC & S32 & A0 & AT & CF & IDS)].
    destruct (@GzDcVU.pre0_facts rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0)
      as (HATOP & Hlo & _ & HSP47).
    pose proof (@GzDcVU.spk_val rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0 HDz) as SPK.
    pose proof (@ATOP_lo rc) as AL.
    unfold GzReadM.GZ_RD_LEN_MAX in HnL.
     
    pose proof (GzReadRunPf.size_pos_gzip g RH HG) as SZP.
    assert (RW : GzReadRun.gz_rdW g) by exact (conj RWB (conj WQ UI)).
    destruct (GzDcL4.decomp_post_run GzReadM.GzToUser n g d f RH MO RW HG SW F2 ER ltac:(lia))
      as (ar & tr & sr & er & lr & RUN & F2r & SWr & ERr).
     
    destruct (GzDcUBU.user_buf_factsU Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B b n PRE0 HDz Hn0 HW
                HC (fun a Ha => proj2 (BPX a Ha)) HPRK) as (BP0 & BB & BIMG & BRR).
     
    assert (BFX : forall b' kb, In b' (gz_blks g) -> Lof d LBL b' = Some kb ->
              In kb (LB ++ LBL) /\ 0 < blk_addr kb /\ 0 <= blk_size kb /\ blk_addr kb + blk_size kb <= ATOP).
    { intros b' kb Hb Hk. destruct HEAP as (_ & HIN & _).
      destruct (HIN b' Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
      pose proof (GzCallConcU.gzc_rheap_posU st _ m kb RHP Hk') as P1.
      destruct (GzCallConcU.gzc_rheap_belowU st _ m kb RHP Hk') as (B1 & B2 & B3).
      split; [exact Hk'|]. split; [exact P1|]. split; [exact B2| exact B3]. }
     
    assert (HPB : 0 < p /\ p + 248 <= 2^47).
    { pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (_ & P1 & _ & B3). lia. }
    assert (HG0 : forall b', In b' (gz_blks g) -> Z.of_N b' < DState.d_alloc_n d).
    { intros b' Hb. destruct HEAP as (_ & HIN & _). destruct (HIN b' Hb) as (kb & Ekb & _).
      pose proof (GzDcVU.bmap_ids _ _ _ _ Ekb) as Hm. destruct IDS as (FI & _).
      apply in_map_iff in Hm as (x & Ex & Hx). rewrite Forall_forall in FI. rewrite <- Ex. exact (FI x Hx). }
     
    set (Q1 := fun h => GzDcKU.QXU m d LB LBL ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          (GzReadP.in_buf b n) (GzDcKU.QUU p g b h)).
    refine (GzDcTCU.post_by_runU _ d st (Q1 n) _ _ ar tr sr er lr RUN _ _).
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
     
    apply (GzErrorNullU.zliftS_run_eq _ (GzDcLU.dprog GzReadM.GzToUser f n ZIface.Z_OK [] g)).
    { cbv beta. unfold GzDcLU.dprog. rewrite GzDcL0.ddecomp_eq. reflexivity. }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    replace a0 with (wz p) by (rewrite <- Ea0; apply Z_to_bv_bv_unsigned).
    assert (HCA : -2^31 <= n < 2^31) by lia.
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
     
    assert (CN1 : rw_cells PS m1 (p + 160) [C8 (wz b)]).
    { apply (GzStateP.rw_cells_agree PS m m1 _ _ CN WM).
      intros a Ha. cbn [cells_size csize] in Ha.
      pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 &
                        (ks & Eks & Eka & Hks) & _).
      assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      destruct (BFX _ _ Hself Eks) as (Hks' & _ & _ & _).
      assert (IBa : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists ks; split; [exact Hks'| lia]).
      pose proof (@GzDcVU.heap_below rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp tp fc lo B PRE0 HDz st
                    (LB ++ LBL) m a RHP IBa) as HBL.
      apply MU. cbn [Frame.outside]. split; [| exact I].
      rewrite (GzDcVU.wa_val a ltac:(lia)). rewrite SPK in HBL. lia. }
    set (ra1 := wz (AddrUS.f_gz_decomp + 128)).
    assert (PRE1 : ZCPREU (Dz - 96) 0 m1 st d LB LBL ra1 (wz (bv_unsigned sp + -96)) tp fc lo B).
    { apply PREk. unfold ra1. rewrite unsigned_lit by lia. vm_compute. reflexivity. }
     
    pose proof (@GzDcKU.kexit_userU rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4
                  s5 s6 s7 s8 s9 s10 s11 j m1 b (GzReadP.in_buf b n) GzDcRGU.pout_rwU PRE0 HDz HPB MU WM) as KEX.
     
    assert (OB1 : forall a, b <= a < b + n -> forall b' kb, In b' (gz_blks g) -> b' <> gz_self g -> Lof d LBL b' = Some kb ->
              blk_addr kb <= a < blk_addr kb + blk_size kb -> exists oo', gz_out g = Some (b', oo')).
    { intros a Ha b' kb Hb Hns Ekb Hab. exfalso. apply (proj1 (BPX a Ha)). right.
      exists b', kb. split; [exact Hb|]. split; [exact Hns|]. split; [exact Ekb| exact Hab]. }
    pose proof HEAP as (NDg & _ & _).
    assert (INV0 : @GzDcVU.INVC rc Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b
                     (GzReadP.in_buf b n) GzDcRGU.pout_rwU m1 st d LBL fc g n []).
    { eapply (GzDcVU.inv_init); [exact PRE0 | exact HDz | exact HPB | exact PRE1 | exact FR1 | exact REP1 | exact CN1
              | exact CA1 | exact (GzDcTCU.heap_narrowD d LBL LB g HEAP) | ..].
      - destruct OUTJ as (junk & OC). exists junk.
        apply (GzDcYU.cells_eq_on m m1 b _ OC). intros a Ha. cbn in Ha.
        assert (Hab : GzReadP.in_buf b n a) by (unfold GzReadP.in_buf; lia).
        destruct (HW a Hab) as (HW1 & HW2).
        apply MU. cbn [Frame.outside]. rewrite GzDcYU.wa_u by lia. split; [lia| exact I].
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
      - intros a Ha. exact (GzDcVU.ma_of_ob (Lof d LBL) g a (proj1 (NoDup_ListNoDup _) NDg) (OB1 a Ha)).
      - exact SZP.
      - rewrite HG. discriminate.
      - exact OB1.
      - unfold GzDcVU.outf. split; [lia|]. split; [exact BP0|]. split; [exact BIMG|]. split; [exact BB|].
        split; [intros a Ha; exact Ha|]. split; [exact TLS|]. split; [lia|].
        intros a Ha. destruct (HW a Ha) as ([H|H] & _); [left; rewrite SPK; lia| right; exact H].
      - exact HV.
      - rewrite SPK. exact BRR. }
     
    apply evt_done.
    exact (@GzDcT1U.head_allU rc Dz GzReadSUW.GZDECOMP_TICKS_WU m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5
             s6 s7 s8 s9 j m1 b (GzReadP.in_buf b n) PRE0 HDz HPB ra1 PRE1 GzDcRGU.pout_rwU HG0 s10 s11 GZERROR_STACK_S
             HDE GZERR GZAVAIL_DEPTH_S HDA HP8 GZAVAIL_K HDI (GzDcRGU.infl_g_of_zcQWU INFQ) GzDcRGU.pout_rwU_w
             GzDcRGU.pout_rwU_sub HPRK (GzDcTCU.hwdec_rangeU b (b + n)) GzDcTCU.hhdr_img_cU GzReadM.GzToUser Q1 KEX
             (DState.d_alloc_n d + 2) f n ZIface.Z_OK [] g m1 st d LBL fc ra t0 t1 t2 (wz 0) a1' a2' a3 a4 a5 a6 a7
             t3 t4 t5 t6 F INV0
             (GzDcL3U.loopok_entry f g d n RH MO RW HG SW F2 ltac:(lia) Hf A0
                ltac:(unfold GzReadSUW.GZDECOMP_TICKS_WU in AT; lia))).
  Qed.
End DcTopUserU.
