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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun LibBlkMap
  GzSeekPinS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP
  GzRewindCaseP GzRewindWalkP GzStateRebuildP ZliftSKitP F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepS
  ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW11 GzSkC1 GzSkC2 GzSkC3 GzSkC4
  GzSkC5 GzSkC6 GzSkC7 GzSkC9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

Local Ltac cpred :=
  cbn [fst snd GzSeekM.gz_seek_copy gz_set_pos gz_set_avail_in gz_set_errmsg gz_set_msg gz_set_err gz_set_skip
       gz_set_past gz_set_eof gz_set_have
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].

Lemma seek_copy_blks : forall g pos, gz_msg g = GzNoMsg -> gz_blks (GzSeekM.gz_seek_copy g pos) = gz_blks g.
Proof. intros g pos Em. unfold gz_blks. cpred. rewrite Em. reflexivity. Qed.

Lemma gz_same_blocks_seek_copy : forall g pos, GzStateRebuildP.gz_same_blocks g (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos. unfold GzStateRebuildP.gz_same_blocks. cpred. repeat split. right. reflexivity. Qed.

Lemma gzrest_seek_copy : forall (m : mem) L p g pos pa ia oa,
  gz_mode g = GZ_READ ->
  gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa 0 ia oa ->
  gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p (GzSeekM.gz_seek_copy g pos) pa 0 ia oa.
Proof.
  intros m L p g pos pa ia oa Hm (Hpb & Hpc & Hmsg & Hbuf & Hs).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [unfold msg_ok; cpred; reflexivity|].
  split; [| exact Hs].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
  - replace (gz_in_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_in_live; cpred; destruct (gz_next_in g); reflexivity).
    exact (buf_ok_empty psegsS m L _ _ _ _ Hi).
  - replace (gz_out_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_out_live; cpred; rewrite Hm; reflexivity).
    exact (buf_ok_empty psegsS m L _ _ _ _ Ho).
Qed.

Lemma ranges_seek_copy : forall g pos, gz_ranges g -> -2^63 <= pos < 2^63 -> 0 <= pos <= GZ_OFF_MAX ->
  gz_ranges (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos H Hp Hp2. unfold gz_ranges, gz_posbound, gz_bytes_ok in *. cpred.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & (B1 & _ & B3 & B4) & _).
  split; [unfold gz_u32; lia|]. split; [exact Hp|].
  split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|].
  split; [unfold gz_s32; lia|]. split; [unfold gz_s32; lia|].
  split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|].
  split; [unfold gz_s64; lia|]. split; [unfold gz_s32, Z_OK; lia|]. split; [unfold gz_u32; lia|].
  split; [exact H21|].
  split; [exact (conj B1 (conj I (conj B3 B4)))|].
  split; [split; lia| lia].
Qed.

Section SkCopyN.
  Context {rc : runConstT}.

  Lemma gzseek64_copy_nomsg_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B disp pos r : Z) (s' : SysState.sysS),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') -> r <> -1 ->
      gz_msg g = GzNoMsg ->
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
    intros until s'. intros Ha1 Ha2 Hw32 HP HL HR Em Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    apply (GzSkC1.seek_copy_ok_implM g offset whence disp pos d st _ _ r s' HP HL HR HF).
    destruct (GzRewindCaseP.rewind_lsfail_d d (DslZlibS.zt_errno (DState.d_t d)) s') as (D1 & D2 & D3 & D4 & D5 & D6).
    pose proof (GzRewindCaseP.sys_lseek_ok_range _ _ _ _ _ _ _ _ HL HR) as HRr.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    assert (Ema : ma = 0) by (destruct Hrest as (_ & _ & Hmsg & _); unfold msg_ok in Hmsg; rewrite Em in Hmsg; exact Hmsg).
    subst ma.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (PSP48 : p + 248 <= bv_unsigned sp - 48)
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
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrPS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrPS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrPS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrPS.d_fabsent < SYS_END AddrPS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    pose proof (GzSeekPinS.gzseek64_plan_pin g offset whence pos HRG Ho (or_intror (or_intror (ex_intro _ disp HP))))
      as HPIN.
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC;
        [| destruct (_ <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|]; discriminate].
      apply andb_prop in EC as [EM EH]. apply Z.eqb_eq in EM, EH.
      injection HP as Edisp Epos. rewrite Epos in Edisp |- *. subst disp.
      assert (Hpos : -2^63 <= pos < 2^63)
        by (rewrite <- Epos; apply GzSkW4.s64_rng).
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
      assert (SC' : sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d))).
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)
                                 | intros ?a ?Ha; cbn [outside]; split; [clear - Ha HSEP2; lia| exact I]
                                 | exact HSYS]. }
      assert (ERR' : rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes.
        clear - HSEP1; lia. }
      assert (SE1 : errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) by (clear - HSEP1; lia).
      assert (SE2 : SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)
        by (clear - HSEP2; lia).
      eapply (GzSkW11.seek_copy_ok_nomsg_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                r s' _ F_tramp_sys_lseek.tramp_sys_lseek_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP48 SPHI PSP48 PSY PER SC' ERR' MI' SE1 SE2 HSEP3 HTP HL HR HRr).
      intros t0' t1' t2' a1' a2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' m'' e2 MU2 WM2 MI2 ST2 SC2 Ee2 ERR2 Hc2.
      rewrite Ee2 in ERR2.
      assert (MUC : munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrPS.d_fabsent, SYS_END AddrPS.d_fabsent);
                           (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
        unfold LSEEK_DEPTH in MU2.
        rewrite (MU2 x ltac:(cbn [outside]; split; [clear - H1; lia| split; [exact H2| split; [exact H3| split; [exact H4|
                                                                                 split; [exact H5| exact I]]]]])).
        apply MU. cbn [outside]. split; [clear - H1; lia| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      GzSkC5.post_nf_i.
      + exact Hpre.
      + clear; lia.
      + exact MUC.
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + rewrite D1. exact SC2.
      + rewrite D2. exact ERR2.
      + exact D4.
      + exact D3.
      + exact D5.
      + exact D6.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn.
          assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
          { destruct Hheap as (_ & HIN & _). destruct Hd as [Hd | (b & k & Hb & HLb & Hr)].
            - exists k0. split; [exact HK0| clear - HKA HKN Hd; lia].
            - destruct (HIN b (GzSkC7.in_tl (gz_blks g) b Hb)) as (k1 & HL1 & HI1).
              rewrite HLb in HL1. injection HL1 as <-.
              exists k. split; [apply in_or_app; right; exact HI1| clear - Hr; lia]. }
          destruct (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          destruct (GzSkC9.heap_not_tsys st (LB ++ LBL) m a HR0 KB) as [N1 N2].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn. rewrite HTPR.
          split; [clear - A1 HATL HLOD; lia| split; [exact N1| split; [exact N2|
            split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]]]]. }
        eapply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m'' _ p g
                 (GzSeekM.gz_seek_copy g pos) pa 0 ia oa _ st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep
                 (gz_same_blocks_seek_copy g pos) (gzrest_seek_copy m _ p g pos pa ia oa EM Hrest)
                 (ranges_seek_copy g pos HRG Hpos HPIN)).
        * intros Hb. exact (Hbf Hb).
        * left. exact EM.
        * exact L1.
        * exact L2.
        * exact L3.
        * exact L4.
        * exact WMC.
        * exact AGR.
        * exact Hc2.
      + unfold gz_in_heap. rewrite (seek_copy_blks g pos Em). exact Hheap.
      + intros _. exact (GzSeekM.gz_rhinv_seek_copy g pos (Hrd EM)).
      + intros HW. exfalso. change (gz_mode g = GZ_WRITE) in HW. rewrite EM in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkCopyN.
