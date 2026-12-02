(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun GzBoundS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRepsCFrame GzReadFrameHU GzRewindU GzSeekSU GzSeekSUK GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipHaveU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU ArmStmtSU GzRheapLawsU GzCallInstSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzTsysLawsU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW8U GzSkC1U GzSkC2U GzSkC3U GzSkC4U GzSkC5U GzSkC6U GzSkC7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Local Ltac skred :=
  cbn [fst snd GzSeekM.gz_seek_skip gz_set_skip gz_set_pos gz_set_next gz_set_have
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].

 
Lemma tail_skip_form : forall g pos, exists h nx ps sk, GzSeekM.gz_seek_tail g pos = (pos, GzSeekM.gz_seek_skip g h nx ps sk).
Proof.
  intros g pos. unfold GzSeekM.gz_seek_tail. cbv zeta. destruct (gz_mode g =? GZ_READ); do 4 eexists; reflexivity.
Qed.

Lemma gz_same_blocks_seek_skip : forall g h nx ps sk, GzStateRebuildP.gz_same_blocks g (GzSeekM.gz_seek_skip g h nx ps sk).
Proof. intros g h nx ps sk. unfold GzStateRebuildP.gz_same_blocks. skred. repeat split. left. reflexivity. Qed.

Lemma gz_in_heap_seek_skip : forall L g h nx ps sk LB, gz_in_heap L g LB -> gz_in_heap L (GzSeekM.gz_seek_skip g h nx ps sk) LB.
Proof. intros L g h nx ps sk LB H. exact H. Qed.

Lemma gzrest_seek_skip : forall (m : mem) L p g h nx ps sk pa ma ia oa,
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa ma ia oa ->
  (gz_bufs g = true -> buf_ok psegsUS m L (gz_out g) oa (fst (gz_out_live g)) (snd (gz_out_live g)) ->
     buf_ok psegsUS m L (gz_out g) oa (fst (gz_out_live (GzSeekM.gz_seek_skip g h nx ps sk)))
       (snd (gz_out_live (GzSeekM.gz_seek_skip g h nx ps sk)))) ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p (GzSeekM.gz_seek_skip g h nx ps sk) pa ma ia oa.
Proof.
  intros m L p g h nx ps sk pa ma ia oa (Hpb & Hpc & Hmsg & Hbuf & Hs) HO.
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|].
  split; [| exact Hs].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split; [exact Hi| exact (HO Hb Ho)].
Qed.

 
Lemma out_live_read_tail : forall (m : mem) L g pos oa,
  gz_mode g = GZ_READ -> gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX -> 0 <= gz_have g ->
  buf_ok psegsUS m L (gz_out g) oa (fst (gz_out_live g)) (snd (gz_out_live g)) ->
  buf_ok psegsUS m L (gz_out g) oa (fst (gz_out_live (snd (GzSeekM.gz_seek_tail g pos))))
    (snd (gz_out_live (snd (GzSeekM.gz_seek_tail g pos)))).
Proof.
  intros m L g pos oa Hm Hle Hmax Hh H.
  unfold GzSeekM.gz_seek_tail. cbv zeta.
  rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in Hmax; lia).
  rewrite Hm, Z.eqb_refl. cbn [snd].
  unfold gz_out_live in H |- *. skred.
  rewrite Hm, Z.eqb_refl in H. rewrite Hm, Z.eqb_refl.
  revert H.
  destruct (Z.gtb_spec (gz_have g) (pos - gz_pos g)) as [Hg|Hg].
  - destruct (Z.ltb_spec 0 (gz_have g)) as [H0|H0]; [|lia].
    destruct (Z.ltb_spec 0 (gz_have g - (pos - gz_pos g))) as [H1|H1]; [|lia].
    intros H. cbn [fst snd] in H |- *. eapply buf_ok_sub; [exact H| lia| lia| lia].
  - destruct (Z.ltb_spec 0 (gz_have g - gz_have g)) as [H1|H1]; [lia|].
    intros H. cbn [fst snd]. exact (buf_ok_empty psegsUS m L _ _ _ _ H).
Qed.

 
Lemma ranges_read_tail : forall g pos, gz_ranges g -> gz_mode g = GZ_READ -> gz_pos g <= pos ->
  pos - gz_pos g <= GzSeekM.GZ_OFF_MAX -> pos <= GzSeekM.GZ_OFF_MAX -> gz_ranges (snd (GzSeekM.gz_seek_tail g pos)).
Proof.
  intros g pos H Hm Hle Hmax Hpm.
  unfold GzSeekM.gz_seek_tail. cbv zeta.
  rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in Hmax; lia).
  rewrite Hm, Z.eqb_refl. cbn [snd].
  unfold gz_ranges, gz_posbound in *. skred.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & H22 & ((S0 & S1) & S2)).
  pose proof H1 as H1u. unfold gz_u32 in H1u. pose proof H2 as H2u. unfold gz_s64 in H2u.
  set (n := if gz_have g >? pos - gz_pos g then pos - gz_pos g else gz_have g).
  assert (HN : 0 <= n <= gz_have g /\ n <= pos - gz_pos g /\ (n = pos - gz_pos g \/ n = gz_have g))
    by (unfold n; destruct (Z.gtb_spec (gz_have g) (pos - gz_pos g)); lia).
  unfold GZ_OFF_MAX, GzSeekM.GZ_OFF_MAX in *.
  rewrite (GzSeekM.s64_id (gz_pos g + n)) by lia.
  rewrite (GzSeekM.s64_id (pos - gz_pos g - n)) by lia.
  split; [unfold gz_u32 in *; lia|].
  split; [unfold gz_s64; lia|].
  split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|]. split; [exact H12|].
  split; [exact H13|]. split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|].
  split; [unfold gz_s64; lia|].
  split; [exact H19|]. split; [exact H20|]. split; [exact H21|]. split; [exact H22|].
  split; [split; lia| lia].
Qed.

 
Lemma c8_mod : forall v, c8 (v mod 2^64) = c8 v.
Proof. intros v. unfold c8. f_equal. apply GzSkW4U.Z_to_bv_cong. apply Z.mod_mod. lia. Qed.

Lemma cells_nx_mod : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros. unfold gz_cells. destruct (gz_next_live g); [reflexivity|]. rewrite c8_mod. reflexivity.
Qed.

Section SkTailR.
  Context {rc : runConstT}.

  Lemma gzseek64_read_tail_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos -> gz_mode g = GZ_READ ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZSEEK64_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      implM psegsUS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
  Proof using rc.
    intros until pos. intros Ha1 Ha2 Hw32 HP MR HpreU HBND.
    assert (CK : GzSkC3U.seek_ok_checks g whence)
      by (apply (GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
    apply (GzSkC1U.seek_pure_implM g offset whence d st _ _ (GzSeekM.gz_seek_tail g pos)
             (GzSkC1U.seek_tail_run ZHooksD.G0 g offset whence pos d HP)).
    destruct HpreU as [Hpre HPU].
    rewrite GzSkStackU.GZSEEK64_STACK_SU_val in Hpre.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7U.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3U.ranges_past g HRG) as HPa.
    pose proof (GzSkC3U.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3U.ranges_how g HRG) as Hhr.
    pose proof (GzSkC3U.ranges_have g HRG) as Hhv.
    destruct (GzSkC4U.bnd_room g HBND Hhv) as (Hxl & Hsk & Hsum).
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5U.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3U.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3U.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| clear - HA1 HN1; lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrUS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrUS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindU.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrUS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrUS.d_fabsent < SYS_END AddrUS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindU.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3U.plan_after_checks g offset whence CK) in HP.
    refine (GzSkC4U.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI _ _ HSP16 HPU Hxl Hsk Hsum).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a2' a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
      assert (Hhc : gz_how g <> COPY).
      { rewrite MR, Z.eqb_refl in EC. cbn [andb] in EC. apply Z.eqb_neq in EC. exact EC. }
      destruct (SysState.s64 (GzSkC3U.seek_pos0 g whence + offset) <? gz_pos g) eqn:EL;
        [destruct (gz_mode g =? GZ_READ); discriminate|].
      injection HP as Epos.
      assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; apply GzSkC7U.ovf_false_dist; [exact HGf| lia]).
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; pose proof (GzSkW4U.s64_rng (GzSkC3U.seek_pos0 g whence + offset));
            unfold GzSeekM.GZ_OFF_MAX; lia).
      rewrite Epos in EL |- *. apply Z.ltb_ge in EL.
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite MR; apply Z.eqb_refl).
      assert (Hxp2 : -2^63 <= gz_pos g <= pos) by lia.
       
      assert (HINH2 : gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g (LB ++ LBL)).
      { destruct Hheap as (HND' & HIN' & HU'). split; [exact HND'|]. split; [| exact HU'].
        intros b Hb. destruct (HIN' b Hb) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik]. }
      assert (NLV : gz_next_live g = (0 <? gz_have g)) by (unfold gz_next_live; rewrite Hrdb; reflexivity).
      assert (PNX : 0 < gz_have g ->
                    0 < (if gz_next_live g then oa + gz_next g else nx mod 2^64)
                    /\ (if gz_next_live g then oa + gz_next g else nx mod 2^64) + gz_have g < 2^64).
      { intros H0. rewrite NLV. replace (0 <? gz_have g) with true by (symmetry; apply Z.ltb_lt; exact H0).
        destruct (GzSkipHaveU.sh_out _ _ _ GzRheapLawsU.gz_rheap_below_U GzRheapLawsU.gz_rheap_pos_U p st (LB ++ LBL) m _ g
                    pa ma ia oa HR0 HINH2 (Hrd MR) H0 Hrest) as [O1 O2].
        split; lia. }
      assert (PNR : 0 <= (if gz_next_live g then oa + gz_next g else nx mod 2^64) < 2^64).
      { destruct (Z.ltb_spec 0 (gz_have g)) as [H0|H0].
        - destruct (PNX H0) as [O1 O2]. clear - O1 O2 H0. lia.
        - rewrite NLV. replace (0 <? gz_have g) with false by (symmetry; apply Z.ltb_ge; exact H0).
          apply Z.mod_pos_bound. lia. }
      assert (PXN : gz_pos g + gz_have g < 2^63).
      { destruct HBND as ((B1 & B2) & B3). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in B3. clear - B1 B3. lia. }
      assert (Hc0 : rw_cells psegsUS m' p (gz_cells g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao
                                          pad1 pad2 zr1 zr2))
        by (rewrite cells_nx_mod; exact Hc').
      eapply (GzSkW8U.seek_read_tail_machine ra gp tp t0 t1 t2 s0 a2' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MR Hrdb Hhr Hhc Hpos Hxp2 HD Hhv Hc0 L1 L2 L3 L4 FR ST'
                LO0 LOSP SPHI PSP2 MI' PNX PNR PXN).
      intros m'' a1' a2'' a3' a4' a5'' a6'' nx' MU2 WM2 MI2 ST2 Hc2.
      assert (EF : GzSeekM.gz_seek_tail g pos = (pos, snd (GzSeekM.gz_seek_tail g pos)))
        by (unfold GzSeekM.gz_seek_tail; cbv zeta; destruct (gz_mode g =? GZ_READ); reflexivity).
      rewrite EF.
      destruct (tail_skip_form g pos) as (h & nx2 & ps & sk & ET).
      assert (HRS : gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (LibBlkMap.bmap (d_blocks d) LBL) p
                      (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa).
      { pose proof (fun Hold => out_live_read_tail m (LibBlkMap.bmap (d_blocks d) LBL) g pos oa MR EL HD (proj1 Hhv) Hold)
          as HN.
        rewrite ET in HN |- *. cbn [snd] in HN |- *.
        apply gzrest_seek_skip; [exact Hrest|]. intros _ Hold. exact (HN Hold). }
      assert (HRG' : gz_ranges (snd (GzSeekM.gz_seek_tail g pos)))
        by exact (ranges_read_tail g pos HRG MR EL HD (proj2 Hpos)).
      assert (HRH' : GzReadM.gz_rhinv (snd (GzSeekM.gz_seek_tail g pos)))
        by exact (GzSeekM.gz_rhinv_seek_tail g pos (Hrd MR) EL HD).
      assert (HSB' : GzStateRebuildP.gz_same_blocks g (snd (GzSeekM.gz_seek_tail g pos)))
        by (rewrite ET; apply gz_same_blocks_seek_skip).
      assert (HMD' : gz_mode (snd (GzSeekM.gz_seek_tail g pos)) = GZ_READ) by (rewrite ET; exact MR).
      assert (HBF' : gz_bufs (snd (GzSeekM.gz_seek_tail g pos)) = false ->
                     gz_in (snd (GzSeekM.gz_seek_tail g pos)) = None /\ gz_out (snd (GzSeekM.gz_seek_tail g pos)) = None)
        by (rewrite ET; exact Hbf).
      assert (HHP' : gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) (snd (GzSeekM.gz_seek_tail g pos)) LBL)
        by (rewrite ET; exact Hheap).
      set (g' := snd (GzSeekM.gz_seek_tail g pos)) in *.
      assert (MUC : munch [(bv_unsigned sp - 32, bv_unsigned sp); (p, p + 152); (p + 160, p + 176)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        rewrite (MU2 x ltac:(cbn [outside]; split; [exact H2| split; [exact H3| exact I]])).
        apply MU. cbn [outside]. split; [exact H1| exact I]. }
      pose proof (wmono_trans psegsUS m m' m'' WM WM2) as WMC.
      GzSkC5U.post_nf_i.
      + exact Hpre.
      + clear; lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _ & _ & H4 & H5 & _).
        split; [intro; apply H1; lia| split; [exact H4| split; [exact H5| exact I]]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUC WMC)
                                 | intros ?a ?Ha; cbn [outside];
                                   split; [clear - Ha HSEP2; lia| split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]]
                                 | exact HSYS].
      + eapply rw_cells_transport; [exact HERR| exact MUC| exact WMC|]. cbn [disjoint_from]. simpl_sizes.
        clear - PER HSEP1; lia.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn. destruct (GzSkC7U.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn.
          split; [clear - A1 HATL HLOD; lia| split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]]. }
        apply (GzStateRebuildP.gzrep_rebuild psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m'' _ p g g'
                 pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep HSB' HRS HRG' HBF'
                 (or_introl HMD') L1 L2 L3 L4 WMC AGR Hc2).
      + exact HHP'.
      + intros _. exact HRH'.
      + intros HW. exfalso. rewrite HMD' in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkTailR.
