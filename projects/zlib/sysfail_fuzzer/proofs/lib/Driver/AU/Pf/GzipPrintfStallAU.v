(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ACntKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRclientInstSAU GzVprintfSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzErrMsgRo2A GzVprintfDepthsAU GzipPrintfStallCutAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.

Section Driver.
Context {rc : runConstT}.
Lemma literal m : C.gzc_glob_shzA m ->
  Callee6a.asan_win m GzVprintfSAU.STALL_SA (Z.of_nat (length GzPrintf_m.STALL_MSG) + 1).
Proof.
  intros [table _].
  assert (row : In (GzVprintfSAU.STALL_SA, GzPrintf_m.STALL_MSG) RoLitSAU.gz_ro_lits).
  { unfold RoLitSAU.gz_ro_lits. repeat first [left; reflexivity|right]. }
  exact (proj2 (GzErrMsgRo2A.gem_ro_lits_msgA m _ _ table row)).
Qed.
Definition contract resv FOK := GzipPrintfStallCutAU.gzv_stall_stmtA resv GzRhinvCAU.gz_rhinvCA
  D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
  D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA FOK.

Local Ltac address := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Local Ltac geometry := first [exact ACntKeepSAU.AI_SA_tp16|exact GlobalShadowAU.gs_frame_AI_SA|solve [address]
  |solve [split; address]|solve [split; apply Z.leb_le; reflexivity]|solve [apply Z.leb_le; reflexivity]].

Theorem run resv FOK : contract resv FOK.
Proof.
  unfold contract.
  apply GzipPrintfStallCutAU.gzv_stall_okA with (MEMCPY_DEPTH_A:=D.MEMCPY_STACK_SA).
  all: [>eapply C.gzc_sys_pre_lawA | eapply C.gzc_errno_cell_lawA | eapply C.gzc_aheap_below_lawA
    | eapply C.gzc_aheap_fp_lawA | eapply C.gzc_sys_pushA | eapply C.gzc_errno_pushA | eapply C.gzc_sys_nextA
    | eapply C.gzc_errno_nextA | eapply C.gzc_aheap_wrA | eapply C.gzc_rauxv_wrA | eapply C.gzc_sched_wrA
    | eapply C.gzc_sys_wrA | eapply C.gzc_errno_wrA | eapply C.gzc_rt_wrA | eapply C.gzc_glob_wrA
    | eapply C.gzc_stksh_wrA | eapply C.gzc_locale_wrA | eapply C.gzc_apres_wr_lawA | eapply C.gzc_apres_transA
    | eapply C.gzc_apres_monoA | eapply C.gzc_apres_listA | eapply C.gzc_apres_shiftA | eapply C.gzc_apres_clientA
    | eapply C.gzc_aclient_aboveA | eapply C.gzc_aclient_stkshA | eapply C.gzc_aclient_heapA | eapply C.gzc_xsys_off_stkshA
    | eapply C.gzc_xsys_belowA | eapply C.gzc_aheap_off_shadowA | eapply C.gzc_aheap_off_xsysA | eapply C.gzc_aheap_id_eqA
    | eapply C.gzc_aheap_above_imgA | intros m s cells; exact (SysCellsP.sys_cells_wf _ _ _ _ cells) | exact literal
    | eapply GzRclientInstSAU.gzc_apres_nonclientA | exact GzVprintfDepthsAU.gzv_top_depthsA ].
  all: geometry.
Qed.
End Driver.
