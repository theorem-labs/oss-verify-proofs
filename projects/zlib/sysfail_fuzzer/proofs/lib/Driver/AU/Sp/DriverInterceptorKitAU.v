(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Cells Step RunConst InitMem Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg RTlsA ArmStmtSAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzipInterceptorPointerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require EkitPresAS A_mnBrE A_mainStmt ASpMainIS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Import ListNotations.
Local Open Scope Z_scope.

Definition pointer := GzipInterceptorPointerAU.pointer.
Definition kit (m : ArmStmtSAU.mem) := LocPin0InstSAU.exit_kitSAU0 m /\ pointer m.
Lemma original m : kit m -> LocPin0InstSAU.exit_kitSAU0 m.
Proof. exact (@proj1 _ _). Qed.

Section Keep.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation SLOT := AddrAUS.d__ZN14__interception13real_strerrorE.

  Lemma slot_range a : SLOT <= a < SLOT + 8 -> ABase.in_ranges (AMalloc_iface.aci AI) a.
  Proof.
    intro inside. rewrite AInstanceFSAU.AI_SA_aci. apply (GlobalShadowAU.covb_in_ranges _ _ _ _ inside).
    vm_compute. reflexivity.
  Qed.
  Lemma slot_outside a : SLOT <= a < SLOT + 8 -> ~ ArmStmtSAU.alib_w a.
  Proof. unfold ArmStmtSAU.alib_w, ArmStmtSAU.A_DSLC_LO, ArmStmtSAU.A_DSLC_HI, RTlsA.RERRNO_A, RTlsA.RATP_A. lia. Qed.

  Lemma run_keep m m' :
    DrvAgree.magree DAUSImg.psegsAUS (fun a => ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtSAU.alib_w a) m m' ->
    pointer m -> pointer m'.
  Proof.
    intros agree ptr. eapply DrvAgree.rw_cells_magree; [exact agree|exact ptr|]. intros a at_slot.
    change (SLOT <= a < SLOT + 8) in at_slot. exact (conj (slot_range a at_slot) (slot_outside a at_slot)).
  Qed.
  Lemma arm_keep F W m m' : ArmStmtSAU.presFA AI F W m m' -> pointer m -> pointer m'.
  Proof.
    intros pres. apply run_keep. eapply EkitPresAS.presFA_magreeSAU; [exact pres|]. tauto.
  Qed.
  Lemma main_keep m m' : DrvAgree.magree DAUSImg.psegsAUS (A_mnBrE.mn_ekeep AI) m m' ->
    pointer m -> pointer m'.
  Proof.
    intros agree ptr. eapply DrvAgree.rw_cells_magree; [exact agree|exact ptr|]. intros a at_slot.
    change (SLOT <= a < SLOT + 8) in at_slot. left. split; [exact (slot_range a at_slot)|].
    intro writes. apply ASpMainIS.mn_iw_lit in writes.
    unfold SysfailMainStmtAU.A_READ_STAGE, SysfailMainStmtAU.A_READ_STAGE_LEN, DAUSImg.PAEF_BLOCK, RTlsA.RERRNO_A, RTlsA.RATP_A in *.
    lia.
  Qed.
  Lemma extend_arm F W m m' : kit m -> ArmStmtSAU.presFA AI F W m m' ->
    LocPin0InstSAU.exit_kitSAU0 m' -> kit m'.
  Proof. intros [_ ptr] pres K. exact (conj K (arm_keep F W m m' pres ptr)). Qed.
  Lemma extend_run m m' : kit m ->
    DrvAgree.magree DAUSImg.psegsAUS (fun a => ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtSAU.alib_w a) m m' ->
    LocPin0InstSAU.exit_kitSAU0 m' -> kit m'.
  Proof. intros [_ ptr] agree K. exact (conj K (run_keep m m' agree ptr)). Qed.
  Lemma extend_main m m' : kit m -> DrvAgree.magree DAUSImg.psegsAUS (A_mnBrE.mn_ekeep AI) m m' ->
    LocPin0InstSAU.exit_kitSAU0 m' -> kit m'.
  Proof. intros [_ ptr] agree K. exact (conj K (main_keep m m' agree ptr)). Qed.
End Keep.
