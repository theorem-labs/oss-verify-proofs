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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRewindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepS
  ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW2 GzSkC1 GzSkC2 GzSkC3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

Lemma signed_range : forall w : bv 64, -2^63 <= bv_signed w < 2^63.
Proof.
  intros w. rewrite zb_signed. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2^64) in R. destruct (Z.ltb_spec (bv_unsigned w) (2^63)); lia.
Qed.

 
Ltac post_nf_i :=
  eapply (@GzSkC2.seek_post_nf _ RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
            SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC
            GzRepsC.gz_infrepC);
  try first [ exact GzRheapLawsP.gz_rheap_below_P
            | exact GzRewindP.rw_heap_apart_xsys
            | exact GzTsysLawsP.gz_rheap_tsys_P
            | exact GzTsysLawsP.gz_rauxv_tsys_P
            | exact GzRpresLawsP.gz_rpres_xP
            | exact GzCallInstS.gz_sched_frameS
            | exact GzCallInstS.gz_sched_belowS
            | exact GzTsysLawsP.gz_sched_apart_tsys_P
            | exact GzRewindP.rw_sched_dstate
            | exact GzRewindP.rw_tsys_below ].

Section SkRef.
  Context {rc : runConstT}.

  Lemma gzseek64_refuse_pre :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      ~ GzSkC3.seek_ok_checks g whence ->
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
    intros until B. intros Ha1 Ha2 Hw32 HP NCK Hpre.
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
    destruct HS as (k0 & HL1 & HA1 & HN1).
    pose proof Hheap as Hheap0. destruct Hheap0 as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k0 HR0 ltac:(apply in_or_app; right; exact HI2))
      as RG.
    unfold RMalloc_iface.rblock_range in RG.
    assert (HPH : p + 248 <= 2^47) by (clear - RG HA1 HN1 HATL HLOD HSPB HB47; lia).
    pose proof (GzSkC3.ranges_mode g HRG) as HMr.
    pose proof (GzSkC3.ranges_err g HRG) as HEr.
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
     
    assert (POST0 : forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
        SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom psegsS))).
    { intros. post_nf_i.
      - exact Hpre.
      - lia.
      - apply munch_refl.
      - apply wmono_refl.
      - exact HMI.
      - exact HSTK.
      - exact HSYS.
      - exact HERR.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact Hrep.
      - exact Hheap.
      - exact Hrd.
      - exact Hwr. }
    subst a0 a2.
    unfold GzSkC3.seek_ok_checks in NCK.
    assert (DMB : ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))
                  \/ ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))).
    { clear - NCK.
      destruct (Z.eq_dec (gz_mode g) GZ_READ); destruct (Z.eq_dec (gz_mode g) GZ_WRITE);
        destruct (Z.eq_dec (gz_err g) 0); destruct (Z.eq_dec (gz_err g) (-5)); tauto. }
    destruct DMB as [[HM2 HE2] | NB].
    -  
      assert (HW2 : whence <> 0 /\ whence <> 1) by (clear - NCK HM2 HE2; split; intro; apply NCK; tauto).
      assert (HW3 : -2^31 <= whence < 2^31) by (clear - Hw32; unfold gz_s32 in Hw32; lia).
      eapply (GzSkW2.seek_whence_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 whence _ Hp HPH HM2 HE2 HW3 (proj1 HW2) (proj2 HW2) Hc L1 L2 L3 L4).
      intros a1' a2' a3' a4' a5' a6'. apply POST0.
    -  
      eapply (GzSkW2.seek_checks_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 _ Hp HPH HMr HEr NB Hc L1 L2 L3 L4).
      intros a1' a2' a3' a4' a5' a6'. apply POST0.
  Qed.
End SkRef.
