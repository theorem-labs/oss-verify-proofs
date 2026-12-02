(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap GzSeekPinS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzRepsC AddrUS RMalloc_iface RMallocTree RMallocRep
  SchedRepSU ArmStmtSU GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkC5U GzSkC14U GzSkC15U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Open Scope Z_scope.
#[local] Abbreviation SCHED := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Section SkTopU.
  Context {rc : runConstT}.

   
  Lemma back_pos_nonneg : forall (m : word -> option byte) L p g offset whence pos,
    gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g -> -2^63 <= offset < 2^63 ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos.
  Proof using.
    intros m L p g offset whence pos Hrep Ho HP.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & HRG & _).
    exact (proj1 (GzSeekPinS.gzseek64_plan_pin g offset whence pos HRG Ho (or_intror (or_introl HP)))).
  Qed.

   
  Lemma seek_back_sign : forall (D : Z) (a0 ra : word) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list MallocBlocks.block) (p : Z) (g : gzst)
      (sp tp : word) (fc : bv 32) (lo B offset whence : Z),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gz_seek_preU rc psegsUS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      D GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
    -2^63 <= offset < 2^63 ->
    forall pos, GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos.
  Proof using.
    intros D a0 ra m st d LB LBL p g sp tp fc lo B offset whence Hpre Ho pos HP.
    destruct Hpre as ((_ & _ & Hrep & _) & _).
    exact (back_pos_nonneg m _ p g offset whence pos Hrep Ho HP).
  Qed.

  Theorem gzseek64_spec_sUK : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek64_spec_sUK_stmt rc psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek64
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
    LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK64_STACK_SU.
  Proof using.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek64_spec_sUK_stmt. intros until B.
    intros Ha1 Ha2 Hw32 Hpre Hbnd.
    assert (Ho : -2^63 <= offset < 2^63)
      by (rewrite <- Ha1; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.signed_range).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC14U.gzseek64_cases ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32
             (seek_back_sign _ a0 ra m st d LB LBL p g sp tp fc lo B offset whence Hpre Ho) Hpre Hbnd).
  Qed.

  Theorem gzseek_spec_sUK : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek_spec_sUK_stmt rc psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
    LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK_STACK_SU.
  Proof using.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek_spec_sUK_stmt. intros until B.
    intros Ha1 Ha2 Hw32 Hpre Hbnd.
    assert (Ho : -2^63 <= offset < 2^63)
      by (rewrite <- Ha1; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.signed_range).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC15U.gzseek_cases ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32
             (seek_back_sign _ a0 ra m st d LB LBL p g sp tp fc lo B offset whence Hpre Ho) Hpre Hbnd).
  Qed.

   
  Corollary gzseek64_spec_sU : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gzseek64_spec_sU_stmt rc psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek64
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
    LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK64_STACK_SU.
  Proof using. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek64_sU_of_K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        gzseek64_spec_sUK). Qed.

  Corollary gzseek_spec_sU : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gzseek_spec_sU_stmt rc psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
    LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK_STACK_SU.
  Proof using. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gzseek_sU_of_K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        gzseek_spec_sUK). Qed.
End SkTopU.
