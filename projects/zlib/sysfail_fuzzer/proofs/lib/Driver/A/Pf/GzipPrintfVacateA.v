(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Spec LinkAsan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzStackDepthsSA GzRepsCA ArmStmtSA
  GzStateKeepA GzRepsCKeepA LocPin0InstSA GzCallA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA PinnedGzipCloseA GzipPositiveCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfVacateCutA GzipRuntimePinA GlobalShadowA.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Section Driver.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
Local Ltac geometry := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA
  |solve [region]|solve [split;region]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
Local Notation ready law := (ltac:(eapply law; geometry)) (only parsing).

Local Definition raw resv (comp:PinnedGzipCloseA.compress resv) :=
  GzipPrintfVacateCutA.gz_vacate_proofA (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L=>Heap.aresv_ok L resv) AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA D.GZERROR_STACK_SA D.MEMSET_STACK_SA
    D.STRERR_STACK_SA D.ERRNO_STACK_SA C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI)
    C.gzc_rt_shbase_lawA (ready C.gzc_pre_frameA) C.gzc_errno_cell_lawA (C.gzc_apres_stk_lawA AI)
    (C.gzc_aheap_above_imgA AI)
    (GzStateKeepA.gz_defrep_frame_of_keepA _ GzRepsCKeepA.gz_defrepCA_keepA)
    (GzStateKeepA.gz_infrep_frame_of_keepA _ GzRepsCKeepA.gz_infrepCA_keepA)
    GzWriteSA.GZCOMP_TICKS_A (C.gzc_aclientA AI)
    (ltac:(apply GzipRuntimePinA.across_stack; eapply LocPin0InstSA.gzc_locpin0_frameA;geometry))
    (proj1 (GzipPositiveCloseA.complete resv comp)) C.gzc_sys_pushA C.gzc_errno_pushA
    (C.gzc_aheap_wrA AI) (C.gzc_apres_wr_lawA AI) (ready C.gzc_rauxv_wrA) (ready C.gzc_sched_wrA)
    (ready C.gzc_rt_wrA) (ready C.gzc_glob_wrA) (C.gzc_stksh_wrA AI) (ready C.gzc_sys_wrA)
    (ready C.gzc_errno_wrA) (C.gzc_apres_transA AI) (C.gzc_apres_shiftA AI) (C.gzc_apres_clientA AI)
    (C.gzc_aclient_aboveA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA C.gzc_xsys_belowA
    (C.gzc_aheap_off_shadowA AI) (ltac:(split;[apply Z.ltb_lt|];reflexivity))
    (C.gzc_aheap_winA AI AciLocaleSA.LOCP_SA ltac:(geometry)) (C.gzc_aheap_blk_eqA AI) (fun m cells=>proj1 cells).

Theorem linked resv (comp : PinnedGzipCloseA.compress resv) T (bound : GzWriteSA.GZCOMP_TICKS_A <= T) :
  GzipVacate.Spec.contract (LinkAsan.image resv T).
Proof. apply LinkAsan.lift. exact (raw resv comp T bound). Qed.

Definition run resv comp T bound := LinkAsan.lower resv T (linked resv comp T bound).
End Driver.
