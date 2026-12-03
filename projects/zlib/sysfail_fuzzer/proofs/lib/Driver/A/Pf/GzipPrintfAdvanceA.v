(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg GzCallA GzCallInstSA GzRclientInstSA GzStackDepthsSA GzRepsCA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA AMalloc_iface AMallocTailI F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfHeadStepA GzVprintfTopLawsA GzVprintfDepthsA GzVprintfKitA GlobalShadowA.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.
Local Notation guard := P.ssp_guard.
Local Notation got_guard := P.got_ssp.
Section Image.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation xsys := (GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (Z_to_bv 64 C.gzc_RATPA)).
Lemma guard_cells :
  (forall bs sp a, guard <= a < guard+8 -> C.gzc_aclientA AI bs sp a /\ ~ xsys a) /\
  (forall L R st bs m i, heap L R st bs m -> got_guard <= i < got_guard+8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa i)=None).
Proof.
  split.
  - intros bs sp a bounds. split.
    + right; left.
      assert (covered : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=guard /\ guard+8<=snd iv)
        by (rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity).
      destruct covered as (iv & present & floor & ceiling). exists iv. split; [exact present|lia].
    + eapply (GzVprintfTopLawsA.gzv_top_nx8A guard); first [exact bounds|reflexivity].
  - intros L R st bs m i allocated bounds. apply (AMalloc_iface.AI_relro AI _ _ _ _ _ allocated).
    pose proof GzVprintfKitA.gzv_got_ssp_relroA. lia.
Qed.

Local Ltac address := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
Local Ltac geometry := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|solve [address]
  |solve [split; address]|solve [split; apply Z.leb_le; reflexivity]|solve [apply Z.leb_le; reflexivity]].
Local Notation ready law := (ltac:(eapply law; first [geometry|idtac])) (only parsing).
Definition advance resv FOK :=
  GzipPrintfHeadStepA.gzv_mid_stepA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA
    C.gzc_glob_shzA ArmStmtSA.atraces_okA (reserve resv) AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzRhinvCA.gz_rhinvCA (C.gzc_aclientA AI) D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA
    D.GZERROR_STACK_SA D.MEMSET_STACK_SA D.MEMCPY_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA (fun _ _=>True)
    D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA FOK AI
    C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) C.gzc_sys_nextA C.gzc_errno_nextA
    (ready C.gzc_aheap_wrA) (ready C.gzc_rauxv_wrA) (ready C.gzc_sched_wrA) (ready C.gzc_sys_wrA) (ready C.gzc_errno_wrA)
    (ready C.gzc_rt_wrA) (ready C.gzc_glob_wrA) (ready C.gzc_stksh_wrA) (ready C.gzc_apres_wr_lawA) (ready C.gzc_apres_transA)
    (ready C.gzc_apres_monoA) (ready C.gzc_apres_listA) (ready C.gzc_apres_shiftA) (ready C.gzc_apres_clientA)
    (ready C.gzc_aclient_aboveA) (ready C.gzc_aclient_stkshA) (ready C.gzc_aclient_heapA) (ready C.gzc_xsys_off_stkshA)
    (ready C.gzc_xsys_belowA) (ready C.gzc_locpin_apresA) GzVprintfTopLawsA.gzv_top_locpin_xsysA
    C.gzc_errno_zapartA (ready C.gzc_aheap_off_shadowA) (ready C.gzc_aheap_off_xsysA) (ready C.gzc_aheap_off_localeA)
    (ready C.gzc_aheap_id_eqA) (ready C.gzc_aheap_above_imgA) GzVprintfDepthsA.gzv_top_depthsA guard_cells
    (fun _ _ _ _ _ allocated => allocated) AMallocTailI.AI_SA_tail8 (ready GzRclientInstSA.gzc_apres_nonclientA).
End Image.
