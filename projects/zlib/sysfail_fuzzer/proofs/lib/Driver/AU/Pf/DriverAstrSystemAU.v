(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA F_tramp_sysm_unlink F_tramp_sysm_get F_tramp_sysm_plan TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA KeepDefsSAU MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrOperationsAU DriverAstrCallsAU
  GzipPrintfPreservationAU SAU_A31_join SAU_A31_proof SAU_A31_pres SystemOperationsAU SAU_A54_note
  SAU_A28_proof SysMemoryAU LiteralReportAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsSAU.
Local Open Scope Z_scope.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Unlink.
Context {rc:runConstT}.
Local Lemma old_restore : SAU_A31_join.sa31_restore LibRepFullA.librepFullA HP AI.
Proof. apply SAU_A31_proof.sa31_restore_proof;
  first [exact SystemOperationsAU.syscall_memory|exact SystemOperationsAU.syscall_state|exact SystemOperationsAU.syscall_errno]. Qed.

Lemma restore : SAU_A31_join.sa31_restore DriverAstrRepAU.rep HP AI.
Proof.
  intros F FB R d s c m m1 m2 lo mid sv sys. cbv zeta. intros ok sp fake fp state length frame shadow first second zero mono1 mono inv stk cells.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) state) as [old buffer].
  destruct (old_restore F FB R d s c m m1 m2 lo mid sv sys ok sp fake fp old length frame shadow
    first second zero mono1 mono inv stk cells) as [after kept].
  split; [|exact kept]. apply DriverAstrRepAU.cells. split; [exact after|].
  pose proof (SAU_A31_pres.stack_bounds31 F ok sp) as bounds.
  eapply GzipPrintfPreservationAU.outside_writes;
    [exact (SAU_A31_pres.join_writes31 F m m1 m2 bounds first second)|exact mono| |exact buffer].
  set (last := AddrAUS.d_sc_astr + 40001).
  assert (low : last <= ATOP_MIN) by (apply Z.leb_le;reflexivity).
  assert (sh : last <= SHB) by (apply Z.leb_le;reflexivity).
  assert (sys_out : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= AddrAUS.d_sc_astr \/ last <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
    by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  pose proof (@ATOP_lo rc). unfold SAU_A31_pres.bounds31 in bounds.
  cbn [SAU_A31_pres.footprint31 disjoint_from fst snd]. fold last. change TrampSysStmt2SAU.UNLINK_DEPTH_A with 4112 in *.
  repeat split; try exact I; try (left;lia);lia.
Qed.

Lemma unlink resv : DriverAstrOperationsAU.operation resv 31%N.
Proof.
  unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of. apply SAU_A31_join.sa31_join;
    first [exact restore|exact DriverAstrCallsAU.literal
      |exact SAU_A54_note.arg_i54A|exact F_tramp_sysm_unlink.tramp_sysm_unlinkSAU_walk|exact F_tramp_sysm_get.tramp_sysm_nfdsSAU_spec|reflexivity].
Qed.
End Unlink.

Section SystemPlan.
Context {rc:runConstT}.
Local Lemma memory : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.MinvcSysSA.minvc_sysGA_stmt DriverAstrRepAU.rep HP AI.
Proof. apply SysMemoryAU.minvc_sysGA;
  first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|destruct AciCellsSAU.cell_sysSAU as (iv & inside & lo & hi); CoreCallsAU.cell_end iv inside]. Qed.
Local Lemma report : LiteralReportAU.report_literal_stmt DriverAstrRepAU.rep HP AI.
Proof. apply LiteralReportAU.report_literal;
  first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|exact DriverAstrCallsAU.runtime]. Qed.
Lemma sysplan resv : DriverAstrOperationsAU.operation resv 28%N.
Proof.
  unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of.
  eapply SAU_A28_proof.sa28A_framed with (frame:=fun m m' => KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m');
    first [reflexivity|exact (F_tramp_sysm_plan.tramp_sysm_planSAU_spec rc)|exact memory|exact report
      |DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|exact GzipPrintfPreservationAU.outside_writes
      |solve [intros m d ps LA LBL [obj _]; exact (SystemOperationsAU.syscall_errno _ _ _ _ _ obj)]
      |solve [intros m m' keep d d' ps LA LBL sys err [obj buffer] H T B E static range;
        split; [exact (SystemOperationsAU.syscall_state m m' d d' ps LA LBL sys err obj H T B E static range)|exact (keep buffer)]]].
Qed.
End SystemPlan.
