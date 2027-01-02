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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP
  GzRewindCaseP GzStateRebuildP ZliftSKitP F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepS
  ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW9 GzSkC1 GzSkC2 GzSkC3 GzSkC4
  GzSkC5 GzSkC6 GzSkC7.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

 
Lemma gzfp_in_blk : forall LB LBL L p g a,
  gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g a ->
  exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k.
Proof.
  intros LB LBL L p g a HH HS HF. destruct HH as (_ & HIN & _).
  destruct HF as [Hs | (b & k & Hb & _ & HLb & Hr)].
  - destruct HS as (k0 & HL0 & HA0 & HN0).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL1 & HI1).
    rewrite HL0 in HL1. injection HL1 as <-.
    exists k0. split; [apply in_or_app; right; exact HI1| lia].
  - destruct (HIN b Hb) as (k1 & HL1 & HI1). rewrite HLb in HL1. injection HL1 as <-.
    exists k. split; [apply in_or_app; right; exact HI1| lia].
Qed.

 
Lemma heap_not_tsys : forall {rc : runConstT} st LB m a,
  RMalloc_iface.RHEAP st LB m -> (exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k) ->
  ~ (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent)
  /\ ~ (errno_addr (Z_to_bv 64 RMallocRep.RATP) <= a < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4).
Proof.
  intros rc st LB m a HR HK. split; intro Hx; apply (GzRewindP.rw_heap_apart_xsys st LB m a HR HK);
    [left; left; exact Hx| left; right; exact Hx].
Qed.

Section SkCopyF.
  Context {rc : runConstT}.

  Lemma gzseek64_copy_fail_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B disp pos : Z) (e' : Z) (s' : SysState.sysS),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (-1, e', s') ->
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
    intros until s'. intros Ha1 Ha2 Hw32 HP HL Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    apply (GzSkC1.seek_copy_fail_implM g offset whence disp pos d st _ _ e' s' HP HL).
    destruct (GzRewindCaseP.rewind_lsfail_d d e' s') as (D1 & D2 & D3 & D4 & D5 & D6).
    set (d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) in *.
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
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3.ranges_fd g HRG) as Hfd.
    pose proof (GzSkC3.ranges_have g HRG) as Hhv.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (AGF0 : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a ->
                   0 <= a < ATOP /\ ~ (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent)
                   /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros a Ha. rewrite HTPR.
      destruct (GzSkC6.gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha) as [A0 A1].
      destruct (heap_not_tsys st (LB ++ LBL) m a HR0 (gzfp_in_blk LB LBL _ p g a Hheap HS Ha)) as [N1 N2].
      split; [exact (conj A0 A1)| split; [exact N1| exact N2]]. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC;
        [| destruct (_ <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|]; discriminate].
      apply andb_prop in EC as [EM EH]. apply Z.eqb_eq in EM, EH.
      injection HP as Edisp Epos. rewrite Epos in Edisp |- *. subst disp.
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
       
      assert (SC' : sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d))).
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact HSYS]. }
      assert (ERR' : rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes. lia. }
      assert (SE1 : errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) by lia.
      assert (SE2 : SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)
        by lia.
      eapply (GzSkW9.seek_copy_fail_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                e' s' _ F_tramp_sys_lseek.tramp_sys_lseek_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP48 SPHI PSP2 SC' ERR' MI' SE1 SE2 HSEP3 HTP HL).
      intros t0' t1' t2' a1' a2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' m'' MU2 WM2 MI2 ST2 SC2 ERR2.
      assert (MUC : munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrPS.d_fabsent, SYS_END AddrPS.d_fabsent);
                           (errno_addr tp, errno_addr tp + 4)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        unfold LSEEK_DEPTH in MU2.
        rewrite (MU2 x ltac:(cbn [outside]; split; [lia| split; [exact H2| split; [exact H3| exact I]]])).
        apply MU. cbn [outside]. split; [lia| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      GzSkC5.post_nf_i.
      + exact Hpre.
      + lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & H2 & H3 & _). split; [exact H1| split; [exact H2| split; [exact H3| exact I]]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + rewrite D1. exact SC2.
      + rewrite D2. exact ERR2.
      + exact D4.
      + exact D3.
      + exact D5.
      + exact D6.
      + eapply gzrep_agree; [exact GzReadFrameP.grf_def_heap_frame_ok| exact GzReadFrameP.grf_inf_heap_frame_ok
                            | exact Hrep| exact WMC| intros b _; reflexivity|].
        intros a Ha. destruct (AGF0 a Ha) as (A0 & A1 & A2). apply MUC.
        assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 AH; lia).
        rewrite EW. cbn [outside]. split; [clear - A0 HATL HLOD; lia| split; [exact A1| split; [exact A2| exact I]]].
      + exact Hheap.
      + exact Hrd.
      + intros HW. exfalso. rewrite EM in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkCopyF.
