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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU ArmStmtSU GzRheapLawsU GzCallInstSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzTsysLawsU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW6U GzSkC1U GzSkC2U GzSkC3U GzSkC4U GzSkC5U GzSkC6U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Lemma in_tl : forall {A : Type} (l : list A) x, In x (tl l) -> In x l.
Proof. intros A l x H. destruct l as [|y l]; [contradiction| right; exact H]. Qed.

 
Lemma set_skip_mode : forall v g, gz_mode (gz_set_skip v g) = gz_mode g. Proof. intros v g; destruct g; reflexivity. Qed.
Lemma set_skip_have : forall v g, gz_have (gz_set_skip v g) = gz_have g. Proof. intros v g; destruct g; reflexivity. Qed.
Lemma set_skip_size : forall v g, gz_size (gz_set_skip v g) = gz_size g. Proof. intros v g; destruct g; reflexivity. Qed.
Lemma set_skip_in : forall v g, gz_in (gz_set_skip v g) = gz_in g. Proof. intros v g; destruct g; reflexivity. Qed.
Lemma set_skip_out : forall v g, gz_out (gz_set_skip v g) = gz_out g. Proof. intros v g; destruct g; reflexivity. Qed.
Lemma set_skip_next_in : forall v g, gz_next_in (gz_set_skip v g) = gz_next_in g.
Proof. intros v g; destruct g; reflexivity. Qed.

Lemma gz_same_blocks_set_skip : forall v g, GzStateRebuildP.gz_same_blocks g (gz_set_skip v g).
Proof. intros v g. destruct g. unfold GzStateRebuildP.gz_same_blocks. cbn. repeat split. left. reflexivity. Qed.

Lemma gzrest_set_skip : forall (m : mem) L p g v pa ma ia oa,
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa ma ia oa ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p (gz_set_skip v g) pa ma ia oa.
Proof. intros m L p g v pa ma ia oa H. destruct g. exact H. Qed.

Lemma gz_ranges_set_skip : forall v g, gz_ranges g -> gz_s64 v -> 0 <= v -> gz_pos g + v + gz_have g <= GZ_OFF_MAX ->
  gz_ranges (gz_set_skip v g).
Proof.
  intros v g H Hv Hs0 Hsum. unfold gz_ranges in *.
  destruct H as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & X16 & X17 & X18
                 & X19 & X20 & X21 & X22 & X23).
  refine (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj X9 (conj X10 (conj X11
            (conj X12 (conj X13 (conj X14 (conj X15 (conj X16 (conj X17 (conj Hv (conj X19 (conj X20 (conj X21
            (conj X22 _)))))))))))))))))))))).
  unfold gz_posbound in *. cbn [gz_set_skip gz_skip gz_pos gz_have]. destruct X23 as [[_ B] _].
  split; [split; [exact Hs0| exact B]| exact Hsum].
Qed.

Lemma gz_in_heap_set_skip : forall L v g LB, gz_in_heap L g LB -> gz_in_heap L (gz_set_skip v g) LB.
Proof. intros L v g LB H. destruct g. exact H. Qed.

 
Lemma ownfp_below : forall {rc : runConstT} st LB LBL m L p g a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 ->
  (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> 0 <= a < ATOP.
Proof.
  intros rc st LB LBL m L p g a HR HH HS HF.
  destruct HH as (_ & HIN & _).
  assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
  { destruct HF as [Hs | (b & k & Hb & HLb & Hr)].
    - destruct HS as (k0 & HL0 & HA0 & HN0).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL1 & HI1).
      rewrite HL0 in HL1. injection HL1 as <-.
      exists k0. split; [apply in_or_app; right; exact HI1| lia].
    - destruct (HIN b (in_tl (gz_blks g) b Hb)) as (k1 & HL1 & HI1). rewrite HLb in HL1. injection HL1 as <-.
      exists k. split; [apply in_or_app; right; exact HI1| lia]. }
  destruct KB as (k & HK & HKr).
  destruct (GzRheapLawsU.gz_rheap_below_U st (LB ++ LBL) m k HR HK) as (B0 & B1 & B2). lia.
Qed.

 
Lemma ovf_false_dist : forall pos0 off xpos, GzSkW4U.ovf_refuse pos0 off xpos = false -> -2^63 <= xpos ->
  SysState.s64 (pos0 + off) - xpos <= GzSeekM.GZ_OFF_MAX.
Proof.
  intros pos0 off xpos H Hx. unfold GzSkW4U.ovf_refuse in H.
  apply orb_false_iff in H as [_ H3]. pose proof (GzSkW4U.s64_rng (pos0 + off)) as R.
  apply andb_false_iff in H3 as [H3|H3]; apply Z.ltb_ge in H3; unfold GzSeekM.GZ_OFF_MAX in *; lia.
Qed.

Section SkTailW.
  Context {rc : runConstT}.

  Lemma gzseek64_write_tail_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos -> gz_mode g = GZ_WRITE ->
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
    intros until pos. intros Ha1 Ha2 Hw32 HP MW HpreU HBND.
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
      by (intros a Ha; apply (ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3U.ranges_past g HRG) as HPa.
    pose proof (GzSkC3U.ranges_pos g HRG) as Hxp.
    destruct (GzSkC4U.bnd_room g HBND (GzSkC3U.ranges_have g HRG)) as (Hxl & Hsk & Hsum).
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
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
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
    -  
      intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a2' a5' a6' m' j MU WM MI' FR ST' Hc'.
      destruct (GzSkW6U.ovf_pass_facts (GzSkC3U.seek_pos0 g whence) offset (gz_pos g) Ho
                  ltac:(rewrite GzSkC4U.pos0_s64; apply GzSkC4U.pos0_gt; assumption)
                  ltac:(rewrite GzSkC4U.pos0_s64; exact HGf)) as [P0 P3].
      rewrite GzSkC4U.pos0_s64 in P0, P3.
      rewrite HGf in HP. cbv beta iota zeta in HP.
      assert (EC : (gz_mode g =? GZ_READ) && (gz_how g =? COPY) = false) by (rewrite MW; reflexivity).
      rewrite EC in HP.
      destruct (SysState.s64 (GzSkC3U.seek_pos0 g whence + offset) <? gz_pos g) eqn:EL;
        [destruct (gz_mode g =? GZ_READ); discriminate|].
      injection HP as Epos.
      assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; apply ovf_false_dist; [exact HGf| lia]).
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; pose proof (GzSkW4U.s64_rng (GzSkC3U.seek_pos0 g whence + offset));
            unfold GzSeekM.GZ_OFF_MAX; lia).
      rewrite Epos in EL, P0, P3 |- *. apply Z.ltb_ge in EL.
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      eapply (GzSkW6U.seek_write_machine ra gp tp t0 t1 t2 s0 a2' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MW Hpos Hxp Hc' L1 L2 L3 L4 FR ST' LO0 LOSP SPHI
                PSP2 MI' (proj1 P0) P3).
      intros r g' m'' a1' a2'' a3' a4' a5'' a6'' HC WM2 MI2 ST2 Hc2.
      destruct HC as [(K & _) | (_ & Er & MU2)]; [apply Z.ltb_lt in K; lia|].
      rewrite (GzSkW6U.seek_tail_write_eq g pos MW) in Er |- *.
      injection Er as Er1 Er2. subst r g'.
      set (v := SysState.s64 (pos - gz_pos g)) in *.
      assert (Hv : v = pos - gz_pos g) by (apply GzSeekM.s64_id; unfold GzSeekM.GZ_OFF_MAX in HD; lia).
      assert (MUC : munch [(bv_unsigned sp - 32, bv_unsigned sp); (p + 112, p + 120)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
        rewrite (MU2 x ltac:(cbn [outside]; split; [exact H2| exact I])). apply MU. cbn [outside]. split; [exact H1| exact I]. }
      pose proof (wmono_trans psegsUS m m' m'' WM WM2) as WMC.
      assert (Hwk : GzWriteRun.gz_wokw (gz_set_skip v g)).
      { destruct (Hwr MW) as [_ Hwi].
        pose proof (GzSeekM.gz_wokw_seek_tail g pos MW (proj1 Hwi) EL HD) as W.
        rewrite (GzSkW6U.seek_tail_write_eq g pos MW) in W. exact W. }
      GzSkC5U.post_nf_i.
      + exact Hpre.
      + clear; lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _ & _ & H4 & _). split; [intro; apply H1; lia| split; [intro; apply H4; lia| exact I]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUC WMC)
                                 | intros ?a ?Ha; cbn [outside];
                                   split; [clear - Ha HSEP2; lia| split; [clear - Ha PSY; lia| exact I]]
                                 | exact HSYS].
      + eapply rw_cells_transport; [exact HERR| exact MUC| exact WMC|]. cbn [disjoint_from]. simpl_sizes.
        clear - PER HSEP1; lia.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn. destruct (ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn.
          split; [clear - A1 HATL HLOD; lia| split; [clear - Hn; lia| exact I]]. }
        apply (GzStateRebuildP.gzrep_rebuild psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m'' _ p g _
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep).
        * apply gz_same_blocks_set_skip.
        * apply gzrest_set_skip. exact Hrest.
        * destruct (Hwr MW) as [Hh0 _].
          apply gz_ranges_set_skip; [exact HRG| | clear - Hv EL; lia|].
          -- clear - Hpos. pose proof (GzSkW4U.s64_rng (pos - gz_pos g)). unfold gz_s64. lia.
          -- rewrite Hh0. clear - Hv Hpos. unfold GZ_OFF_MAX, GzSeekM.GZ_OFF_MAX in *. lia.
        * intros Hb. rewrite GzSkW6U.gz_bufs_set_skip in Hb. rewrite set_skip_in, set_skip_out. exact (Hbf Hb).
        * right. rewrite set_skip_mode. exact MW.
        * exact L1.
        * exact L2.
        * exact L3.
        * exact L4.
        * exact WMC.
        * exact AGR.
        * exact Hc2.
      + apply gz_in_heap_set_skip. exact Hheap.
      + intros HRd. exfalso. rewrite set_skip_mode, MW in HRd. unfold GZ_READ, GZ_WRITE in HRd. clear - HRd; lia.
      + intros _. destruct (Hwr MW) as [Hh0 Hwi]. split; [rewrite set_skip_have; exact Hh0|].
        apply (GzSkC5U.whinv_agree136 m m'' _ p g _ Hwi Hwk (set_skip_size v g) (set_skip_in v g)
                 (set_skip_next_in v g)).
        intros a Ha. apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha Hp HPH; lia).
        rewrite EW. cbn [outside]. split; [clear - Ha PSP; lia| split; [clear - Ha; lia| exact I]].
  Qed.
End SkTailW.
