(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Spec LinkCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU ArmStmtSAU
  GzLeafKeepAU GzRepsCKeepAU LocPin0InstSAU GzCallAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU GzipPositiveCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfVacateCutAU GzipRuntimePinAU GlobalShadowAU.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Section Driver.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Local Ltac geometry := first [exact ACntKeepSAU.AI_SA_tp16|exact GlobalShadowAU.gs_frame_AI_SA
  |solve [region]|solve [split;region]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
Local Notation ready law := (ltac:(eapply law; geometry)) (only parsing).

Local Definition raw resv (comp:PinnedGzipCloseAU.compress resv) :=
  GzipPrintfVacateCutAU.gz_vacate_proofA (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>Heap.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA
    StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI)
    C.gzc_rt_shbase_lawA (ready C.gzc_pre_frameA) C.gzc_errno_cell_lawA (C.gzc_apres_stk_lawA AI)
    (C.gzc_aheap_above_imgA AI)
    (GzLeafKeepAU.gz_defrep_frame_of_keepA _ GzRepsCKeepAU.gz_defrepCA_keepA)
    (GzLeafKeepAU.gz_infrep_frame_of_keepA _ GzRepsCKeepAU.gz_infrepCA_keepA)
    (C.gzc_aclientA AI)
    (ltac:(apply GzipRuntimePinAU.across_stack; eapply LocPin0InstSAU.gzc_locpin0_frameA;geometry))
    (GzipPositiveCloseAU.writer_compression resv comp) C.gzc_sys_pushA C.gzc_errno_pushA
    (C.gzc_aheap_wrA AI) (C.gzc_apres_wr_lawA AI) (ready C.gzc_rauxv_wrA) (ready C.gzc_sched_wrA)
    (ready C.gzc_rt_wrA) (ready C.gzc_glob_wrA) (C.gzc_stksh_wrA AI) (ready C.gzc_sys_wrA)
    (ready C.gzc_errno_wrA) (C.gzc_apres_transA AI) (C.gzc_apres_shiftA AI) (C.gzc_apres_clientA AI)
    (C.gzc_aclient_aboveA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA C.gzc_xsys_belowA
    (C.gzc_aheap_off_shadowA AI) (ltac:(split;[apply Z.ltb_lt|];reflexivity))
    (C.gzc_aheap_winA AI AciLocaleSAU.LOCP_SAU ltac:(geometry)) (C.gzc_aheap_blk_eqA AI) (fun m cells=>cells).

Theorem linked resv (comp : PinnedGzipCloseAU.compress resv) T (bound : GzWriteSAU.GZCOMP_TICKS_AU <= T) :
  GzipVacate.Spec.contract (LinkCombined.image resv T).
Proof. apply LinkCombined.lift. exact (raw resv comp T bound). Qed.

Definition run resv comp T bound := LinkCombined.lower resv T (linked resv comp T bound).
End Driver.
