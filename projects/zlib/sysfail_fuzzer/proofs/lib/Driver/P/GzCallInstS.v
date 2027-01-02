(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst MState Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface GzCallP ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMalloc_ifaceP RMallocRep TrampSysStmt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.    
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzCallInst.
Context {rc : runConstT}.

 
Lemma gz_sched_frameS : GzCallP.GZ_SCHED_FRAME psegsS (@sched_repS DslZlibS.zt DslZlibS.zobj) sched_fpS.
Proof.
  intros m m' d R _ E. apply (sched_repS_eq m m' d); [| exact R].
  intros a Ha. apply E. unfold wa. rewrite unsigned_lit; [exact Ha|].
  unfold sched_fpS, PAEF_BLOCK, PAEF_EXT in Ha. lia.
Qed.

 
Lemma gz_sched_belowS : @GzCallP.GZ_SCHED_BELOW rc sched_fpS.
Proof.
  intros a Ha. pose proof (@ATOP_lo rc) as HA.
  unfold sched_fpS, PAEF_BLOCK, PAEF_EXT in Ha. lia.
Qed.

 
Lemma gz_prelro_frameS_of : forall prelro0 : mem -> Prop,
  (forall m, prelro0 m <-> (forall a, RDriver_iface.PRELRO_LO <= a < RDriver_iface.PRELRO_HI -> m (wz a) = None)) ->
  @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0.
Proof.
  intros prelro0 HP m m' H0 _ E. apply (proj2 (HP m')). pose proof (proj1 (HP m) H0) as H1. intros a Ha.
  pose proof (@ATOP_lo rc) as HA.
  unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
  rewrite E; [apply H1; unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI; exact Ha|].
  unfold wz. rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma gz_prelro_frameS : @GzCallP.GZ_PRELRO_FRAME rc psegsS
  (fun m => forall a, RDriver_iface.PRELRO_LO <= a < RDriver_iface.PRELRO_HI -> m (wz a) = None).
Proof. apply gz_prelro_frameS_of. intros m. reflexivity. Qed.

 
Lemma gz_prelro_frameS_arm : @GzCallP.GZ_PRELRO_FRAME rc psegsS ArmStmtS.prelro_cells0.
Proof. apply gz_prelro_frameS_of. intros m. reflexivity. Qed.



Lemma gz_prelro_hstoreS : @GzCallP.GZ_PRELRO_HSTORE rc psegsS RMalloc_iface.RHEAP ArmStmtS.prelro_cells0.
Proof.
  intros st LB m m' H0 HR _ E. unfold ArmStmtS.prelro_cells0 in *. intros a Ha.
  pose proof (@ATOP_lo rc) as HA.
  unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
  assert (UA : bv_unsigned (wz a) = a) by (unfold wz; apply unsigned_lit; lia).
  rewrite (E (wz a)).
  - apply H0. unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI. exact Ha.
  - rewrite UA. lia.
  - rewrite UA. intros (k & Hk & Hin).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as (_ & _ & _ & _ & R).
    lia.
Qed.



Lemma gz_sched_fp_imageS : forall a, sched_fpS a -> AddrPS.img_lo <= a < AddrPS.img_hi.
Proof. intros a Ha. unfold sched_fpS, PAEF_BLOCK, PAEF_EXT in Ha. lia. Qed.

Lemma gz_errno_imageS : forall a,
  errno_addr (Z_to_bv 64 RMallocRep.RATP) <= a < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 ->
  AddrPS.img_lo <= a < AddrPS.img_hi.
Proof.
  intros a Ha. unfold RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. lia.
Qed.

Lemma gz_sys_imageS : forall a,
  TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
  AddrPS.img_lo <= a < AddrPS.img_hi.
Proof. intros a Ha. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. lia. Qed.
End GzCallInst.
