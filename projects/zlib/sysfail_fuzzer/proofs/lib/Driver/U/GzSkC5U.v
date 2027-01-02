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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRepsCFrame GzReadFrameHU GzRewindU GzSeekSU GzSeekSUK GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU ArmStmtSU GzRheapLawsU GzCallInstSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzTsysLawsU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW2U GzSkW4U GzSkC1U GzSkC2U GzSkC3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Lemma signed_range : forall w : bv 64, -2^63 <= bv_signed w < 2^63.
Proof.
  intros w. rewrite zb_signed. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2^64) in R. destruct (Z.ltb_spec (bv_unsigned w) (2^63)); lia.
Qed.

 
Lemma evt_flat : forall (Q : machine_state -> Prop) ms, evt psegsUS (evt psegsUS Q) ms -> evt psegsUS Q ms.
Proof. intros Q ms H. eapply evt_cut; [exact H| intros ms' H'; exact H']. Qed.

 
Ltac post_nf_i :=
  eapply (@GzSkC2U.seek_post_nf _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
            SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC);
  try first [ exact GzRheapLawsU.gz_rheap_below_U
            | exact GzRewindU.rw_heap_apart_xsys
            | exact GzTsysLawsU.gz_rheap_tsys_U
            | exact GzTsysLawsU.gz_rauxv_tsys_U
            | exact GzRpresLawsU.gz_rpres_xU
            | exact GzCallInstSU.gz_sched_frameSU
            | exact GzCallInstSU.gz_sched_belowSU
            | exact GzTsysLawsU.gz_sched_apart_tsys_U
            | exact GzRewindU.rw_sched_dstate
            | exact GzRewindU.rw_tsys_below
            | exact LibBlkMap.bmap_In ].

 
Lemma whinv_agree136 : forall (m m' : mem) L p g g',
  GzCallP.gz_whinv psegsUS m L p g -> GzWriteRun.gz_wokw g' ->
  gz_size g' = gz_size g -> gz_in g' = gz_in g -> gz_next_in g' = gz_next_in g ->
  (forall a, p + 136 <= a < p + 144 -> m' (wa a) = m (wa a)) ->
  GzCallP.gz_whinv psegsUS m' L p g'.
Proof.
  intros m m' L p g g' [Hw Hs] Hw' Esz Ein Eni Ha. split; [exact Hw'|]. intros Hz. rewrite Esz in Hz.
  destruct (Hs Hz) as (b & s & k & E & Hk & Hc). exists b, s, k. rewrite Ein, Eni.
  split; [exact E|]. split; [exact Hk|].
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' (p + 136) _ Hc). intros a Hr.
  cbn [cells_size csize c8 Nat.add] in Hr. apply Ha. lia.
Qed.

 
Lemma gzfp_below : forall {rc : runConstT} st LB LBL m L p g a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 ->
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
  destruct (GzRheapLawsU.gz_rheap_below_U st (LB ++ LBL) m k HR HK) as (B0 & B1 & B2). lia.
Qed.

Section SkRef.
  Context {rc : runConstT}.

   
  Lemma post_frame :
    forall (ra sp gp tp s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m m' : mem)
           (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z) (g : gzst) (lo B D : Z)
           (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      @GzSeekPS.gz_seek_pre rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        D GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      48 <= D ->
      munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp) ->
      GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
        SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS)).
  Proof using rc.
    intros until t6'. intros Hpre HD MU WM MI' ST'.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (AGF : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a -> m' (wa a) = m (wa a)).
    { intros a Ha. destruct (gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha) as [A0 A1].
      apply MU. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
      rewrite EW. cbn [outside]. split; [lia| exact I]. }
    post_nf_i.
    - exact Hpre.
    - exact HD.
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
    - eapply gzrep_agree; [exact GzReadFrameHU.grfh_def_heap_frame_ok| exact GzReadFrameHU.grfh_inf_heap_frame_ok
                          | exact Hrep| exact WM| intros b _; reflexivity| exact AGF].
    - exact Hheap.
    - exact Hrd.
    - intros HW. destruct (Hwr HW) as [Hh0 Hwi]. split; [exact Hh0|].
      apply (whinv_agree136 m m' _ p g g Hwi (proj1 Hwi) eq_refl eq_refl eq_refl).
      intros a Ha. apply AGF. left. lia.
  Qed.

  Lemma gzseek64_refuse_pre :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      ~ GzSkC3U.seek_ok_checks g whence ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZSEEK64_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HP NCK HpreU.
    apply (GzSkC1U.seek_pure_implM g offset whence d st _ _ (-1, g)
             (GzSkC1U.seek_refuse_run ZHooksD.G0 g offset whence d HP)).
    destruct HpreU as [Hpre HPU].
    rewrite GzSkStackU.GZSEEK64_STACK_SU_val in Hpre.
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
    pose proof (GzSkC3U.ranges_mode g HRG) as HMr.
    pose proof (GzSkC3U.ranges_err g HRG) as HEr.
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3U.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (EPI : forall (a1' a2' a4' a5' a6' : word) (m' : mem) (j : list byte),
      munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp + -32) ->
      rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
      evt psegsUS
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st)
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' (Z_to_bv 64 (-1)) a4'
                 a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrUS.f_gzseek64 + 160)) fc None m' (seg_rom psegsUS))).
    { intros a1' a2' a4' a5' a6' m' j MU WM MI' ST' FR.
      apply (GzSkW4U.seek_epi ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2'
               (Z_to_bv 64 (-1)) a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' sp lo j s1 s0 ra _
               FR ST' LO0 LOSP SPHI eq_refl).
      intros ST2.
      exact (post_frame ra sp gp tp s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' st d LB LBL p g lo B 8272
               t0 t1 t2 a1' a2' (Z_to_bv 64 (-1)) a4' a5' a6' a7 t3 t4 t5 t6 Hpre ltac:(lia) MU WM MI' ST2). }
    subst a0 a2.
    unfold GzSkC3U.seek_ok_checks in NCK.
    assert (DMB : ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))
                  \/ ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))).
    { clear - NCK.
      destruct (Z.eq_dec (gz_mode g) GZ_READ); destruct (Z.eq_dec (gz_mode g) GZ_WRITE);
        destruct (Z.eq_dec (gz_err g) 0); destruct (Z.eq_dec (gz_err g) (-5)); tauto. }
    apply evt_flat.
    destruct DMB as [[HM2 HE2] | NB].
    -  
      assert (HW2 : whence <> 0 /\ whence <> 1) by (clear - NCK HM2 HE2; split; intro; apply NCK; tauto).
      assert (HW3 : -2^31 <= whence < 2^31) by (clear - Hw32; unfold gz_s32 in Hw32; lia).
      refine (GzSkW2U.seek_whence_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 whence lo _ Hp HPH HM2 HE2 HW3 (proj1 HW2) (proj2 HW2) Hc L1 L2 L3 L4 _
                HSTK LO0 LOSP SPHI HSP16 (or_introl PSP) HMI HPU).
      intros a1' a2' a4' a5' a6' m' j MU WM MI' ST' FR _. exact (EPI a1' a2' a4' a5' a6' m' j MU WM MI' ST' FR).
    -  
      refine (GzSkW2U.seek_checks_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 lo _ Hp HPH HMr HEr NB Hc L1 L2 L3 L4 _
                HSTK LO0 LOSP SPHI HSP16 (or_introl PSP) HMI HPU).
      intros a1' a2' a4' a5' a6' m' j MU WM MI' ST' FR _. exact (EPI a1' a2' a4' a5' a6' m' j MU WM MI' ST' FR).
  Qed.
End SkRef.
