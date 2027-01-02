(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require RewindUbsan.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun GzBoundS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzStateRebuildP ZliftSKitP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzHandleSU GzRepsC GzRepsCFrame GzReadFrameHU
  GzCallConcU AddrUS RMalloc_iface RMallocTree RMallocRep SchedRepSU ArmStmtSU GzCallInstSU GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW13U GzSkC2U GzSkC3U GzSkC4U GzSkC5U GzSkC7U GzSkC8U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation RHEAPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RAUXVU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok.
#[local] Abbreviation RATPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP.
#[local] Abbreviation PRELROU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0.
#[local] Abbreviation DEFREPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFREPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation RPRESU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres.
#[local] Abbreviation SFPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU.
#[local] Abbreviation FABSU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent.
#[local] Abbreviation F64U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek64.

 
Lemma pure_zliftS_implM : forall A (mm : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS) st
    (Q : A * DS -> PState -> machine_state -> Prop) ms (a : A),
  mm (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, ZHooksS.gs0 d) ->
  evt psegsUS (Q (a, d) st) ms -> implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mm d) st Q ms.
Proof.
  intros A mm d st Q ms a HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0 mm d a (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                        (fun _ => DslMonad.retD a) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. apply implM_ret. exact HE.
Qed.

 
Definition seek_back_res (a : Z * gzst) (pos : Z) : Z * gzst :=
  let '(rr, g1) := a in if rr =? -1 then (-1, g1) else GzSeekM.gz_seek_tail g1 pos.

 
Lemma blks_same_blocks : forall g g', GzStateRebuildP.gz_same_blocks g g' -> forall b, In b (gz_blks g') -> In b (gz_blks g).
Proof.
  intros g g' HS b Hb.
  pose proof (GzStateRebuildP.owned_same_blocks g g' HS b) as HO.
  destruct HS as (Es & _).
  unfold gz_owned in HO. unfold gz_blks in Hb |- *. unfold gz_blks in HO.
  rewrite Es in Hb. cbn [In] in Hb |- *. cbn [tl] in HO.
  destruct Hb as [Hb|Hb]; [left; exact Hb| right; exact (HO Hb)].
Qed.

Section SkBack.
  Context {rc : runConstT}.

   
  Definition back_q1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (d : DS)
      (LB LBL : list MallocBlocks.block) (lo p : Z) (g : gzst) (m : mem) (B pos : Z)
      : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => exists (m1 : mem) (j : list byte),
      munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 /\ wmono psegsUS m m1
      /\ rw_cells psegsUS m1 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK psegsUS FABSU RHEAPU RPRESU LibBlkMap.lbl_rel
           LibBlkMap.bmap SCHED SFPU RAUXVU DEFREPU INFREPU
           (Z_to_bv 64 (F64U + 396)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp (Z_to_bv 64 p) (Z_to_bv 64 pos)
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m1 B res st' ms'.

  Lemma seek_back_seq :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z) (rw1 : Z * gzst) (t1g : Z) (sy1 : SysState.sysS) (e1 : Z)
           (l1 : list ZHooksD.zev),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos ->
      @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gz_seek_preU rc psegsUS FABSU RHEAPU LibBlkMap.lbl_rel
        LibBlkMap.bmap SCHED RAUXVU RATPU PRELROU DEFREPU INFREPU
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK64_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g
        sp tp fc lo B ->
      GzSeekM.gzrewind_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)
        = Prog.MRet (rw1, ZHooksS.mkGS t1g (d_sched32 d) (d_cfg d) sy1 e1 l1) ->
      rw1 = (-1, g) \/ rw1 = (0, gz_reset_m g) ->
      GzBoundS.gz_bndU g ->
      implM psegsUS (GzSeekPS.gzseek64_z g offset whence d) st
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK psegsUS FABSU RHEAPU RPRESU LibBlkMap.lbl_rel
           LibBlkMap.bmap SCHED SFPU RAUXVU DEFREPU INFREPU
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 F64U) fc None m (seg_rom psegsUS)).
  Proof using rc.
    intros until l1. intros Ha1 Ha2 Hw32 HP Hpos0 HpreU Hrun Hrw Hbnd.
    assert (CK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks g whence)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
    pose proof HP as HP0.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.plan_after_checks g offset whence CK) in HP0.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW4U.ovf_refuse
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_pos0 g whence) offset (gz_pos g)) eqn:HGf;
      [discriminate|].
    cbv beta iota zeta in HP0.
    destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
    destruct (SysState.s64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_pos0 g whence + offset) <? gz_pos g) eqn:EL;
      [|discriminate].
    destruct (gz_mode g =? GZ_READ) eqn:EMb; [|discriminate].
    injection HP0 as Epos. apply Z.eqb_eq in EMb. rename EMb into EM.
    assert (Hhc : gz_how g <> COPY).
    { cbn [andb] in EC. apply Z.eqb_neq in EC. exact EC. }
    rewrite Epos in EL. apply Z.ltb_lt in EL.
     
    pose proof HpreU as HpreU0. destruct HpreU0 as [Hpre HPU].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK64_STACK_SU_val in Hpre.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & HCP).
    pose proof HCP as HCP0.
    destruct HCP0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC7U.ownfp_below st LB LBL m _ p g a HR0 Hheap HS);
          left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.ranges_past g HRG) as HPa.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.ranges_pos g HRG) as Hxp.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.ranges_how g HRG) as Hhr.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.ranges_have g HRG) as Hhv.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC4U.bnd_room g Hbnd Hhv) as (BR1 & BR2 & BR3).
    assert (Ho : -2^63 <= offset < 2^63)
      by (rewrite <- Ha1; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.signed_range).
    assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
      by (rewrite <- Epos;
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW4U.s64_rng
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_pos0 g whence + offset));
          unfold GzSeekM.GZ_OFF_MAX; lia).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset)
      by (rewrite <- Ha1; symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence)
      by (rewrite <- Ha2; symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by (clear - LO0 LOSP SPHI; lia); clear; lia).
    assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
    subst a0 a1 a2.
     
    unfold GzSeekPS.gzseek64_z, GzSeekM.gzseek64_m. rewrite HP. cbv beta iota.
    apply (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0
             (fun hk => GzSeekM.gzrewind_m hk g)
             (fun pr hk => let '(rr, g1) := pr in
                           if rr =? -1 then ZIface.sret (-1, g1) else ZIface.sret (GzSeekM.gz_seek_tail g1 pos))
             d rw1 t1g sy1 e1 l1 (seek_back_res rw1 pos) t1g sy1 e1 [] st
             (back_q1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B pos) _ _ Hrun).
    -  
      intros l. destruct Hrw as [-> | ->]; reflexivity.
    -  
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC4U.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 offset whence lo _ Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP)
                HMI _ _ HSP16 HPU BR1 BR2 BR3).
      1: { intros HOV. rewrite HOV in HGf. discriminate. }
      intros _ a2' a5' a6' m1 j MU0 WM0 MI1 FR1 ST1 Hc1. rewrite Epos.
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW13U.seek_back_to_call ra gp tp t0 t1 t2 s0 a2' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos sp _ Hp HPH EM Hrdb Hhr Hhc Hpos Hxp EL Hc1 L1 L2 L3 L4 _).
      intros a1' a2'' a3' a4'.
       
      assert (AGF : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a -> m1 (wa a) = m (wa a)).
      { intros a Ha. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha)
          as [A0 A1].
        apply MU0. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
        rewrite EW. cbn [outside]. split; [lia| exact I]. }
      assert (PRE1 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gz_seek_preU rc psegsUS FABSU RHEAPU LibBlkMap.lbl_rel
                       LibBlkMap.bmap SCHED RAUXVU RATPU PRELROU DEFREPU INFREPU
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS
                       (Z_to_bv 64 p) (Z_to_bv 64 (F64U + 396)) m1 st d LB LBL p g (Z_to_bv 64 (bv_unsigned sp + -32))
                       tp fc lo B).
      { split; [| exact HPU].
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZREWIND_STACK_SU_val.
        split; [apply unsigned_lit; lia|]. split; [exact Hp|].
        split.
        { eapply gzrep_agree; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_def_heap_frame_ok
                              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_inf_heap_frame_ok
                              | exact Hrep| exact WM0| intros b _; reflexivity| exact AGF]. }
        split; [exact Hheap|]. split; [exact Hrd|].
        split; [intros HW; exfalso; rewrite EM in HW; unfold GZ_READ, GZ_WRITE in HW; lia|].
        apply (GzDpostSeqP.gz_call_pre_push psegsUS FABSU RHEAPU LibBlkMap.lbl_rel
                 SCHED SFPU RAUXVU RATPU PRELROU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_frameU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rauxv_frameU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_frameU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_belowU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_prelro_frameU
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_tls_belowU
                 8272 GzSeekPS.GZSEEK_TICKS 8208 GzSeekPS.GZSEEK_TICKS m m1 st d LB LBL
                 ra (Z_to_bv 64 (F64U + 396)) sp tp fc (bv_unsigned sp + -32) lo B HCP).
        - lia.
        - lia.
        - lia.
        - lia.
        - replace (bv_unsigned sp - (bv_unsigned sp + -32)) with 32 by lia. reflexivity.
        - lia.
        - vm_compute. reflexivity.
        - exact MU0.
        - exact WM0.
        - exact MI1.
        - exact ST1. }
      eapply implM_mono.
      { exact (RewindUbsan.lower (Z_to_bv 64 (F64U + 396))
                 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 pos) (Z_to_bv 64 p)
                 a1' a2'' a3' a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g lo B PRE1). }
      intros res st' ms' HPOST. exists m1, j. split; [exact MU0|]. split; [exact WM0|]. split; [exact FR1| exact HPOST].
    -  
      intros d1 s1' ms1 HQ1. destruct HQ1 as (m1 & j & MU0 & WM0 & FR1 & HPOST).
       
      assert (XNF : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a -> a < bv_unsigned sp - 32).
      { intros a Ha. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha)
          as [A0 A1]. lia. }
      destruct Hrw as [Hrw1 | Hrw1]; subst rw1.
      +  
        apply (pure_zliftS_implM _ _ d1 s1' _ ms1 (-1, g) eq_refl).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK in HPOST. cbv beta iota in HPOST.
        destruct HPOST as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc' & m2 & LBL'
                           & Ems & CPOST & REP2 & HEAP2 & RD2 & WR2 & FK2 & LK2 & BK2).
        subst ms1.
        pose proof CPOST as CPOST0. destruct CPOST0 as (DP2 & _).
        destruct DP2 as (MI2 & ST2 & _ & _ & _ & RP2 & _).
        rewrite USP in ST2.
        assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m1 m2 (bv_unsigned sp + -32) _ FR1).
          intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          assert (RA0 : 0 <= a < 2^64) by (clear - Ha LO0 LOSP SPHI; lia).
          refine (proj1 (RP2 a RA0 _ _)).
          - left. rewrite USP. clear - Ha; lia.
          - intros [HX|HX]; [pose proof (XNF a HX) as XA; clear - XA Ha; lia|].
            unfold GzCallP.gz_xsys in HX.
            destruct HX as [HX|[HX|HX]]; [clear - HX Ha HSEP2; lia| clear - HX Ha HSEP1; lia|].
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallInstSU.gz_sched_belowSU a HX) as [S0 S1].
            clear - S1 Ha HATL HLOD; lia. }
        replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST2 by lia.
        match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
          replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW13U.seek_back_fail_after (Z_to_bv 64 (F64U + 396)) gp tp
                  u0 u1 u2 (Z_to_bv 64 p) (Z_to_bv 64 pos) ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F2 fc' m2 lo sp j s1 s0 ra _ FR2 ST2 LO0 LOSP SPHI _).
        intros ST3.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK. cbv beta iota.
        do 18 eexists.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC2U.seek_post_last9; [| exact FK2| exact LK2| exact BK2].
        split; [reflexivity|].
        split.
        { eapply (GzDpostSeqP.gz_call_post_seq_w psegsUS FABSU RHEAPU RPRESU
                    LibBlkMap.lbl_rel SCHED SFPU RAUXVU RATPU PRELROU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_hstoreU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_belowU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_xU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rauxv_hstoreU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_frameU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_belowU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_heap_apart_xsysU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_transU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_weakenU
                    8272 GzSeekPS.GZSEEK_TICKS
                    m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc fc' lo B
                    m1 m2 m2 _ _ s1' d1 LBL' HCP).
          - rewrite USP. lia.
          - intros x Hx _. apply MU0. cbn [outside]. rewrite USP in Hx. split; [lia| exact I].
          - exact WM0.
          - exact CPOST.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI2.
          - rewrite USP. exact (proj2 (stk_split psegsUS m2 lo (bv_unsigned sp - 32) (bv_unsigned sp) ST3 ltac:(lia))).
          - intros a Ha. exact Ha. }
        split; [exact REP2|]. split; [exact HEAP2|]. split; [exact RD2| exact WR2].
      +  
        set (g1 := gz_reset_m g) in *.
        apply (pure_zliftS_implM _ _ d1 s1' _ ms1 (GzSeekM.gz_seek_tail g1 pos) eq_refl).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK in HPOST. cbv beta iota in HPOST.
        destruct HPOST as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc' & m2 & LBL'
                           & Ems & CPOST & REP2 & HEAP2 & RD2 & WR2 & FK2 & LK2 & BK2).
        subst ms1.
        pose proof CPOST as CPOST0. destruct CPOST0 as (DP2 & _).
        destruct DP2 as (MI2 & ST2 & _ & RH2 & _ & RP2 & _).
        rewrite USP in ST2.
        assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m1 m2 (bv_unsigned sp + -32) _ FR1).
          intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          assert (RA0 : 0 <= a < 2^64) by (clear - Ha LO0 LOSP SPHI; lia).
          refine (proj1 (RP2 a RA0 _ _)).
          - left. rewrite USP. clear - Ha; lia.
          - intros [HX|HX]; [pose proof (XNF a HX) as XA; clear - XA Ha; lia|].
            unfold GzCallP.gz_xsys in HX.
            destruct HX as [HX|[HX|HX]]; [clear - HX Ha HSEP2; lia| clear - HX Ha HSEP1; lia|].
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallInstSU.gz_sched_belowSU a HX) as [S0 S1].
            clear - S1 Ha HATL HLOD; lia. }
        replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST2 by lia.
        assert (EMg1 : gz_mode g1 = GZ_READ) by (unfold g1, gz_reset_m; cbv zeta; exact EM).
        destruct (GzSeekM.gz_reset_m_pos_have g) as [Ep1 Eh1]. fold g1 in Ep1, Eh1.
        pose proof REP2 as REP20.
        destruct REP20 as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao'
                           & pad1' & pad2' & zr1' & zr2' & HS' & Hc2 & L1' & L2' & L3' & L4' & HRG' & Hrest' & Hbf' & Hmd'
                           & Hap').
        assert (Hpos' : 0 <= pos <= GzSeekM.GZ_OFF_MAX) by (clear - Hpos0 Hpos; lia).
        match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
          replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW13U.seek_back_ok_after (Z_to_bv 64 (F64U + 396)) gp tp
                  u0 u1 u2 (Z_to_bv 64 p) ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc' m2
                  p g1 pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2' pos lo sp j s1 s0 ra _
                  Hp HPH EMg1 Eh1 Ep1 Hpos' Hc2 L1' L2' L3' L4' FR2 ST2 LO0 LOSP SPHI (or_introl PSP) MI2 _).
        intros m' a1'' a2'' a3'' a4'' a5'' a6'' nx'' MU3 WM3 MI3 ST3 Hc3.
        assert (EF : GzSeekM.gz_seek_tail g1 pos = (pos, snd (GzSeekM.gz_seek_tail g1 pos)))
          by (unfold GzSeekM.gz_seek_tail; cbv zeta; destruct (gz_mode g1 =? GZ_READ); reflexivity).
        rewrite EF.
        assert (EL1 : gz_pos g1 <= pos) by (clear - Ep1 Hpos0; lia).
        assert (HD1 : pos - gz_pos g1 <= GzSeekM.GZ_OFF_MAX) by (rewrite Ep1; clear - Hpos'; lia).
        assert (Hhv1 : 0 <= gz_have g1) by (clear - Eh1; lia).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.tail_skip_form g1 pos) as (h & nx2 & ps & sk & ET).
        set (L1m := LibBlkMap.bmap (d_blocks d1) LBL') in *.
        assert (HRS : gzrest psegsUS DEFREPU INFREPU m2 L1m p (snd (GzSeekM.gz_seek_tail g1 pos)) pa' ma' ia' oa').
        { pose proof (fun Hold => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.out_live_read_tail m2 L1m g1 pos oa' EMg1
                                    EL1 HD1 Hhv1 Hold) as HN.
          rewrite ET in HN |- *. cbn [snd] in HN |- *.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.gzrest_seek_skip; [exact Hrest'|].
          intros _ Hold. exact (HN Hold). }
        assert (HRG1 : gz_ranges (snd (GzSeekM.gz_seek_tail g1 pos)))
          by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.ranges_read_tail g1 pos HRG' EMg1 EL1 HD1 (proj2 Hpos')).
        assert (HRH1 : GzReadM.gz_rhinv (snd (GzSeekM.gz_seek_tail g1 pos)))
          by exact (GzSeekM.gz_rhinv_seek_tail g1 pos (RD2 EMg1) EL1 HD1).
        assert (HSB1 : GzStateRebuildP.gz_same_blocks g1 (snd (GzSeekM.gz_seek_tail g1 pos)))
          by (rewrite ET; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.gz_same_blocks_seek_skip).
        assert (HMD1 : gz_mode (snd (GzSeekM.gz_seek_tail g1 pos)) = GZ_READ) by (rewrite ET; exact EMg1).
        assert (HBF1 : gz_bufs (snd (GzSeekM.gz_seek_tail g1 pos)) = false ->
                       gz_in (snd (GzSeekM.gz_seek_tail g1 pos)) = None
                       /\ gz_out (snd (GzSeekM.gz_seek_tail g1 pos)) = None)
          by (rewrite ET; exact Hbf').
        assert (HHP1 : gz_in_heap L1m (snd (GzSeekM.gz_seek_tail g1 pos)) LBL') by (rewrite ET; exact HEAP2).
         
        assert (K1 : exists k, In k LBL' /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
        { destruct HS' as (k0 & HL1 & HA1 & HN1). destruct HEAP2 as (_ & HIN & _).
          destruct (HIN (gz_self g1) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
          rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [exact HI2| clear - HA1 HN1; lia]. }
        destruct K1 as (k1 & HK1 & HKA1 & HKN1).
        set (g' := snd (GzSeekM.gz_seek_tail g1 pos)) in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK. cbv beta iota.
        do 18 eexists.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC2U.seek_post_last9; [| exact FK2| exact LK2|].
        2: { intros b Hb Hb'. exact (BK2 b Hb (blks_same_blocks g1 g' HSB1 b Hb')). }
        split; [reflexivity|].
        split.
        { eapply (GzDpostSeqP.gz_call_post_seq_w psegsUS FABSU RHEAPU RPRESU
                    LibBlkMap.lbl_rel SCHED SFPU RAUXVU RATPU PRELROU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_hstoreU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_belowU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_xU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rauxv_hstoreU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_frameU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_belowU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_heap_apart_xsysU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_transU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_weakenU
                    8272 GzSeekPS.GZSEEK_TICKS
                    m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc fc' lo B
                    m1 m2 m' _ _ s1' d1 LBL' HCP).
          - rewrite USP. lia.
          - intros x Hx _. apply MU0. cbn [outside]. rewrite USP in Hx. split; [lia| exact I].
          - exact WM0.
          - exact CPOST.
          - intros x _ HnX. apply MU3. cbn [outside].
            assert (HXw : ~ (p <= bv_unsigned x < p + 176)).
            { intros Hw. apply HnX. split.
              - left. clear - Hw; lia.
              - exists k1. split; [apply in_or_app; right; exact HK1| clear - Hw HKA1 HKN1; lia]. }
            split; [clear - HXw; lia| split; [clear - HXw; lia| exact I]].
          - exact WM3.
          - exact MI3.
          - rewrite USP. exact (proj2 (stk_split psegsUS m' lo (bv_unsigned sp - 32) (bv_unsigned sp) ST3 ltac:(lia))).
          - intros a Ha. exact Ha. }
        split.
        { assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp L1m (gz_owned g1) a) ->
                        ~ gz_state_w p a -> m' (wa a) = m2 (wa a)).
          { intros a Hd Hn.
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC7U.ownfp_below s1' LB LBL' m2 L1m p g1 a RH2 HEAP2 HS' Hd)
              as [A0 A1].
            apply MU3. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
            rewrite EW. cbn [outside]. unfold gz_state_w in Hn.
            split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]. }
          exact (GzStateRebuildP.gzrep_rebuild psegsUS DEFREPU INFREPU m2 m' L1m p g1 g'
                   pa' ma' ia' oa' nx'' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2'
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_def_heap_frame_ok
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_inf_heap_frame_ok
                   REP2 HSB1 HRS HRG1 HBF1 (or_introl HMD1) L1' L2' L3' L4' WM3 AGR Hc3). }
        split; [exact HHP1|].
        split; [intros _; exact HRH1|].
        intros HW. exfalso. rewrite HMD1 in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkBack.
