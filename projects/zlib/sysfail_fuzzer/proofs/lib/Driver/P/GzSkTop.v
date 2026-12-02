(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap GzSeekPinS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzRepsC AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS
  ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkC5 GzSkC14 GzSkC15.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Open Scope Z_scope.
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

Section SkTop.
  Context {rc : runConstT}.

   
  Lemma back_pos_nonneg : forall (m : word -> option byte) L p g offset whence pos,
    gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> -2^63 <= offset < 2^63 ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos.
  Proof using.
    intros m L p g offset whence pos Hrep Ho HP.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & HRG & _).
    exact (proj1 (GzSeekPinS.gzseek64_plan_pin g offset whence pos HRG Ho (or_intror (or_introl HP)))).
  Qed.

  Theorem gzseek64_spec_s : @GzSeekPS.gzseek64_spec_s_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzseek64
    RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok
    RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8240.
  Proof using.
    unfold GzSeekPS.gzseek64_spec_s_stmt. intros until B. intros Ha1 Ha2 Hw32 Hpre.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    apply (GzSkC14.gzseek64_cases ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32); [| exact Hpre].
    intros pos HP. destruct Hpre as (_ & _ & Hrep & _).
    exact (back_pos_nonneg m _ p g offset whence pos Hrep Ho HP).
  Qed.

  Theorem gzseek_spec_s : @GzSeekPS.gzseek_spec_s_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzseek
    RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok
    RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8240.
  Proof using.
    unfold GzSeekPS.gzseek_spec_s_stmt. intros until B. intros Ha1 Ha2 Hw32 Hpre.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    apply (GzSkC15.gzseek_cases ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32); [| exact Hpre].
    intros pos HP. destruct Hpre as (_ & _ & Hrep & _).
    exact (back_pos_nonneg m _ p g offset whence pos Hrep Ho HP).
  Qed.
End SkTop.
