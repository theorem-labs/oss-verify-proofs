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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzBoundS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzSeekSU GzSeekSUK GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMallocTree RMallocRep SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW6U GzSkC1U GzSkC3U GzSkC4U GzSkC5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Section SkRef2.
  Context {rc : runConstT}.

  Lemma gzseek64_refuse_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      GzSkC3U.seek_ok_checks g whence ->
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
    intros until B. intros Ha1 Ha2 Hw32 HP CK HpreU HBND.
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
      by (intros a Ha; apply (GzSkC5U.gzfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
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
    subst a0 a1 a2.
    rewrite (GzSkC3U.plan_after_checks g offset whence CK) in HP.
    refine (GzSkC4U.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI _ _ HSP16 HPU Hxl Hsk Hsum).
    -  
      intros _ a1' a2' a5' a6' m' MU WM MI' ST' _.
      eapply GzSkC5U.post_frame; [exact Hpre| lia| exact MU| exact WM| exact MI'| exact ST'].
    -  
      intros HGf a2' a5' a6' m' j MU WM MI' FR ST' Hc'.
      destruct (GzSkW6U.ovf_pass_facts (GzSkC3U.seek_pos0 g whence) offset (gz_pos g) Ho
                  ltac:(rewrite GzSkC4U.pos0_s64; apply GzSkC4U.pos0_gt; assumption)
                  ltac:(rewrite GzSkC4U.pos0_s64; exact HGf)) as [P0 P3].
      rewrite GzSkC4U.pos0_s64 in P0, P3.
      rewrite HGf in HP. cbv zeta in HP.
      set (pos := SysState.s64 (GzSkC3U.seek_pos0 g whence + offset)) in *.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
      destruct (pos <? gz_pos g) eqn:EL; [|discriminate].
      destruct (gz_mode g =? GZ_READ) eqn:ER; [discriminate|].
      assert (MW : gz_mode g = GZ_WRITE).
      { destruct CK as ([M|M] & _ & _); [rewrite M in ER; discriminate| exact M]. }
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (pose proof (GzSkW4U.s64_rng (GzSkC3U.seek_pos0 g whence + offset)); unfold GzSeekM.GZ_OFF_MAX; lia).
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      eapply (GzSkW6U.seek_write_machine ra gp tp t0 t1 t2 s0 a2' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MW Hpos Hxp Hc' L1 L2 L3 L4 FR ST' LO0 LOSP SPHI
                PSP2 MI' (proj1 P0) P3).
      intros r g' m'' a1' a2'' a3' a4' a5'' a6'' HC WM2 MI2 ST2 Hc2.
      destruct HC as [(_ & Er & Eg & Em) | (K & _)]; [| exfalso; congruence].
      subst r g' m''.
      eapply GzSkC5U.post_frame; [exact Hpre| lia| exact MU| exact WM| exact MI2| exact ST2].
  Qed.
End SkRef2.
