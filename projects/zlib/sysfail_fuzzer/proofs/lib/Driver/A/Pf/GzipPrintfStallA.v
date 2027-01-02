(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzRclientInstSA GzStackDepthsSA GzVprintfSA RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzErrMsgRo2A GzVprintfDepthsA GzipPrintfStallCutA.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.

Section Driver.
Context {rc : runConstT}.
Lemma literal m : C.gzc_glob_shzA m ->
  Callee6a.asan_win m GzVprintfSA.STALL_SA (Z.of_nat (length GzPrintf_m.STALL_MSG) + 1).
Proof.
  intros [table _].
  assert (row : In (GzVprintfSA.STALL_SA, GzPrintf_m.STALL_MSG) RoLitSA.gz_ro_lits).
  { unfold RoLitSA.gz_ro_lits. repeat first [left; reflexivity|right]. }
  exact (proj2 (GzErrMsgRo2A.gem_ro_lits_msgA m _ _ table row)).
Qed.
Definition contract resv FOK := GzipPrintfStallCutA.gzv_stall_stmtA resv GzRhinvCA.gz_rhinvCA
  D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA
  D.MEMSET_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA FOK.

Local Ltac address := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
Local Ltac geometry := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|solve [address]
  |solve [split; address]|solve [split; apply Z.leb_le; reflexivity]|solve [apply Z.leb_le; reflexivity]].

Theorem run resv FOK : contract resv FOK.
Proof.
  unfold contract.
  apply GzipPrintfStallCutA.gzv_stall_okA with (MEMCPY_DEPTH_A:=D.MEMCPY_STACK_SA).
  all: [>eapply C.gzc_sys_pre_lawA | eapply C.gzc_errno_cell_lawA | eapply C.gzc_aheap_below_lawA
    | eapply C.gzc_aheap_fp_lawA | eapply C.gzc_sys_pushA | eapply C.gzc_errno_pushA | eapply C.gzc_sys_nextA
    | eapply C.gzc_errno_nextA | eapply C.gzc_aheap_wrA | eapply C.gzc_rauxv_wrA | eapply C.gzc_sched_wrA
    | eapply C.gzc_sys_wrA | eapply C.gzc_errno_wrA | eapply C.gzc_rt_wrA | eapply C.gzc_glob_wrA
    | eapply C.gzc_stksh_wrA | eapply C.gzc_locale_wrA | eapply C.gzc_apres_wr_lawA | eapply C.gzc_apres_transA
    | eapply C.gzc_apres_monoA | eapply C.gzc_apres_listA | eapply C.gzc_apres_shiftA | eapply C.gzc_apres_clientA
    | eapply C.gzc_aclient_aboveA | eapply C.gzc_aclient_stkshA | eapply C.gzc_aclient_heapA | eapply C.gzc_xsys_off_stkshA
    | eapply C.gzc_xsys_belowA | eapply C.gzc_aheap_off_shadowA | eapply C.gzc_aheap_off_xsysA | eapply C.gzc_aheap_id_eqA
    | eapply C.gzc_aheap_above_imgA | intros m s cells; exact (SysCellsP.sys_cells_wf _ _ _ _ cells) | exact literal
    | eapply GzRclientInstSA.gzc_apres_nonclientA | exact GzVprintfDepthsA.gzv_top_depthsA ].
  all: geometry.
Qed.
End Driver.
