(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzRepsC AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS
  ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkC14.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

Section SkGzseek.
  Context {rc : runConstT}.

  Lemma gzseek_cases :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      (forall pos, GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos) ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek_z g offset whence d) st
        (GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HBK Hpre.
    change (GzSeekPS.gzseek_z g offset whence d) with (GzSeekPS.gzseek64_z g offset whence d).
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    zstep.
    apply evt_done.
    exact (GzSkC14.gzseek64_cases ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HBK Hpre).
  Qed.
End SkGzseek.
