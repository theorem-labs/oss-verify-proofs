(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Cells Step RunConst InitMem Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg RTlsA ArmStmtSA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA EkitPresAS A_mnBrE A_mainStmt ASpMainIS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
Import ListNotations.
Local Open Scope Z_scope.

Definition pointer (m : ArmStmtSA.mem) :=
  rw_cells DASImg.psegsAS m AddrAS.d__ZN14__interception13real_strerrorE [C8 (Z_to_bv 64 AddrAS.f_strerror)].
Definition kit (m : ArmStmtSA.mem) := LocPin0InstSA.exit_kitSA0 m /\ pointer m.
Lemma original m : kit m -> LocPin0InstSA.exit_kitSA0 m.
Proof. exact (@proj1 _ _). Qed.

Section Keep.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation SLOT := AddrAS.d__ZN14__interception13real_strerrorE.

  Lemma runtime L RNG st LB m : pointer m -> AMalloc_iface.AHEAP AI L RNG st LB m ->
    RtCellsA.rt_cellsA m -> GzCallInstSA.gzc_rt_cellsA m.
  Proof.
    intros ptr heap rt. split; [exact rt|]. exists (Z_to_bv 64 0).
    split; [exact ptr|]. split.
    - set (off := AddrAS.a__ZN6__lsan19DisableInThisThreadEv_1).
      set (cs := [C8 (Z_to_bv 64 16)]).
      apply (rw_cells_recast DASImg.psegsAS m off [CB (length (cells_bytes cs)) (cells_bytes cs)] cs).
      + apply rw_cells_image0.
        * intros a inside. rewrite <- (Nodes.wa_unsigned_id a).
          apply (AMalloc_iface.AI_relro AI L RNG st LB m heap).
          change (off <= bv_unsigned a < off + 8) in inside.
          unfold off, ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia.
        * vm_compute. reflexivity.
        * vm_compute. discriminate.
        * vm_compute. discriminate.
      + cbn. repeat split; exact I.
      + cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
      + reflexivity.
    - split; [|vm_compute; reflexivity].
      change (rw_cells DASImg.psegsAS m (ABase.ATP + 16) [C4 (Z_to_bv 64 0)]).
      exact (AInstanceFSA.AI_SA_tp16 L RNG st LB m heap).
  Qed.

  Lemma slot_range a : SLOT <= a < SLOT + 8 -> ABase.in_ranges (AMalloc_iface.aci AI) a.
  Proof.
    intro inside. rewrite AInstanceFSA.AI_SA_aci. apply (AciRowsSA.covb_in_ranges _ _ _ _ inside).
    vm_compute. reflexivity.
  Qed.
  Lemma slot_outside a : SLOT <= a < SLOT + 8 -> ~ ArmStmtSA.alib_w a.
  Proof. unfold ArmStmtSA.alib_w, ArmStmtSA.A_DSLC_LO, ArmStmtSA.A_DSLC_HI, RTlsA.RERRNO_A, RTlsA.RATP_A. lia. Qed.

  Lemma run_keep m m' :
    DrvAgree.magree DASImg.psegsAS (fun a => ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtSA.alib_w a) m m' ->
    pointer m -> pointer m'.
  Proof.
    intros agree ptr. eapply DrvAgree.rw_cells_magree; [exact agree|exact ptr|]. intros a at_slot.
    change (SLOT <= a < SLOT + 8) in at_slot. exact (conj (slot_range a at_slot) (slot_outside a at_slot)).
  Qed.
  Lemma arm_keep F W m m' : ArmStmtSA.presFA AI F W m m' -> pointer m -> pointer m'.
  Proof.
    intros pres. apply run_keep. eapply EkitPresAS.presFA_magreeSA; [exact pres|]. tauto.
  Qed.
  Lemma main_keep m m' : DrvAgree.magree DASImg.psegsAS (A_mnBrE.mn_ekeep AI) m m' ->
    pointer m -> pointer m'.
  Proof.
    intros agree ptr. eapply DrvAgree.rw_cells_magree; [exact agree|exact ptr|]. intros a at_slot.
    change (SLOT <= a < SLOT + 8) in at_slot. left. split; [exact (slot_range a at_slot)|].
    intro writes. apply ASpMainIS.mn_iw_lit in writes.
    unfold A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN, DASImg.PAEF_BLOCK, RTlsA.RERRNO_A, RTlsA.RATP_A in *.
    lia.
  Qed.
  Lemma extend_arm F W m m' : kit m -> ArmStmtSA.presFA AI F W m m' ->
    LocPin0InstSA.exit_kitSA0 m' -> kit m'.
  Proof. intros [_ ptr] pres K. exact (conj K (arm_keep F W m m' pres ptr)). Qed.
  Lemma extend_run m m' : kit m ->
    DrvAgree.magree DASImg.psegsAS (fun a => ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtSA.alib_w a) m m' ->
    LocPin0InstSA.exit_kitSA0 m' -> kit m'.
  Proof. intros [_ ptr] agree K. exact (conj K (run_keep m m' agree ptr)). Qed.
  Lemma extend_main m m' : kit m -> DrvAgree.magree DASImg.psegsAS (A_mnBrE.mn_ekeep AI) m m' ->
    LocPin0InstSA.exit_kitSA0 m' -> kit m'.
  Proof. intros [_ ptr] agree K. exact (conj K (main_keep m m' agree ptr)). Qed.
End Keep.
