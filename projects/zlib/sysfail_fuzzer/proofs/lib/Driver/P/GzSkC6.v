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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepS
  ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW6 GzSkC1 GzSkC2 GzSkC3 GzSkC4
  GzSkC5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

 
Lemma whinv_agree136 : forall (m m' : mem) L p g g',
  GzCallP.gz_whinv psegsS m L p g -> GzWriteRun.gz_wokw g' ->
  gz_size g' = gz_size g -> gz_in g' = gz_in g -> gz_next_in g' = gz_next_in g ->
  (forall a, p + 136 <= a < p + 144 -> m' (wa a) = m (wa a)) ->
  GzCallP.gz_whinv psegsS m' L p g'.
Proof.
  intros m m' L p g g' [Hw Hs] Hw' Esz Ein Eni Ha. split; [exact Hw'|]. intros Hz. rewrite Esz in Hz.
  destruct (Hs Hz) as (b & s & k & E & Hk & Hc). exists b, s, k. rewrite Ein, Eni.
  split; [exact E|]. split; [exact Hk|].
  apply (GzRepsCFrame.rw_cells_agree_pw m m' (p + 136) _ Hc). intros a Hr.
  cbn [cells_size csize c8 Nat.add] in Hr. apply Ha. lia.
Qed.

 
Lemma gzfp_below : forall {rc : runConstT} st LB LBL m L p g a,
  RMalloc_iface.RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 ->
  gzfp L p g a -> 0 <= a < ATOP.
Proof.
  intros rc st LB LBL m L p g a HR HH HS HF.
  destruct HH as (_ & HIN & _).
  assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
  { destruct HF as [Hs | (b & k & Hb & _ & HLb & Hr)].
    - destruct HS as (k0 & HL0 & HA0 & HN0).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL1 & HI1).
      rewrite HL0 in HL1. injection HL1 as <-.
      exists k0. split; [apply in_or_app; right; exact HI1| lia].
    - destruct (HIN b Hb) as (k1 & HL1 & HI1). rewrite HLb in HL1. injection HL1 as <-.
      exists k. split; [apply in_or_app; right; exact HI1| lia]. }
  destruct KB as (k & HK & HKr).
  destruct (GzRheapLawsP.gz_rheap_below_P st (LB ++ LBL) m k HR HK) as (B0 & B1 & B2). lia.
Qed.

Section SkRef2.
  Context {rc : runConstT}.

  Lemma gzseek64_refuse_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      GzSkC3.seek_ok_checks g whence ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HP CK Hpre.
    apply (GzSkC1.seek_pure_implM g offset whence d st _ _ (-1, g)
             (GzSkC1.seek_refuse_run ZHooksD.G0 g offset whence d HP)).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (gzfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (POSTF : forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      stk psegsS m' lo (bv_unsigned sp) ->
      GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
        SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsS))).
    { intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST'.
       
      assert (AGF : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a -> m' (wa a) = m (wa a)).
      { intros a Ha. destruct (gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha) as [A0 A1].
        apply MU. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
        rewrite EW. cbn [outside]. split; [lia| exact I]. }
      GzSkC5.post_nf_i.
      - exact Hpre.
      - lia.
      - eapply munch_weaken; [| exact MU]. unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _). split; [intro; apply H1; lia| exact I].
      - exact WM.
      - exact MI'.
      - exact ST'.
      - eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact HSYS].
      - eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - eapply gzrep_agree; [exact GzReadFrameP.grf_def_heap_frame_ok| exact GzReadFrameP.grf_inf_heap_frame_ok
                            | exact Hrep| exact WM| intros b _; reflexivity| exact AGF].
      - exact Hheap.
      - exact Hrd.
      - intros HW. destruct (Hwr HW) as [Hh0 Hwi]. split; [exact Hh0|].
        apply (whinv_agree136 m m' _ p g g Hwi (proj1 Hwi) eq_refl eq_refl eq_refl).
        intros a Ha. apply AGF. left. lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    -  
      intros _ a2' a5' a6' m' MU WM MI' ST' _. apply POSTF; assumption.
    -  
      intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv zeta in HP.
      set (pos := SysState.s64 (GzSkC3.seek_pos0 g whence + offset)) in *.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
      destruct (pos <? gz_pos g) eqn:EL; [|discriminate].
      destruct (gz_mode g =? GZ_READ) eqn:ER; [discriminate|].
      assert (MW : gz_mode g = GZ_WRITE).
      { destruct CK as ([M|M] & _ & _); [rewrite M in ER; discriminate| exact M]. }
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (pose proof (GzSkW4.s64_rng (GzSkC3.seek_pos0 g whence + offset)); unfold GzSeekM.GZ_OFF_MAX; lia).
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      eapply (GzSkW6.seek_write_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MW Hpos Hxp Hc' L1 L2 L3 L4 FR ST' LO0 LOSP SPHI
                PSP2 MI').
      intros r g' m'' a1' a2' a4' a5'' a6'' HC WM2 MI2 ST2 Hc2.
      destruct HC as [(_ & Er & Eg & Em) | (K & _)]; [| exfalso; congruence].
      subst r g' m''. apply POSTF; assumption.
  Qed.
End SkRef2.
