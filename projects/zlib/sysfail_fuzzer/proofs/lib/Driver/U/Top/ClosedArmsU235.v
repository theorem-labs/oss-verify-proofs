(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec Ubsan Inner InnerUbsan.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzBmapHead GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzGrantInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface ArmStmtSU GzOpenSUB
  GzCallConcU GzCstoreU GzHeapRdLawsU GzRpresFreshU GzRheapApartU
  F_tramp_sys_open F_tramp_sys_fcntl F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRclientSplitU GzRpresLawsU LR_FD_RANGE_PU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU GzDopenPfU GzCalleeFSU GzSspLawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2_proof gzdopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_35 AsmArmsU_36 ClosedArmsU235Wrap ClosedArmsU235Site ClosedArmsU27.
Open Scope Z_scope.

Section OpenArms.
Context {rc : runConstT}.
Local Ltac bound := repeat split; apply Z.leb_le; vm_compute; reflexivity.
Local Ltac open_law :=
  first [ exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU
        | exact GzCallConcU.gzc_rpres_stkU | exact GzCallConcU.gzc_rauxv_frameU
        | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU
        | exact GzCallConcU.gzc_prelro_frameU | exact GzCallConcU.gzc_rheap_hstoreU
        | exact GzCallConcU.gzc_rpres_xU | exact GzCallConcU.gzc_rauxv_hstoreU
        | exact GzCallConcU.gzc_heap_apart_xsysU | exact GzCallConcU.gzc_rpres_transU
        | exact GzCallConcU.gzc_rpres_weakenU | exact GzCallConcU.gzc_rheap_disjU
        | exact GzCallConcU.gzc_prelro_rpresU | exact GzCallConcU.gzc_rpres_clientU
        | exact GzCallConcU.gzc_rpres_listU | exact GzCallConcU.gzc_tls_clientU
        | exact GzCallConcU.gzc_rclient_aboveU | exact GzCallConcU.gzc_bmap_keepU
        | exact GzCallConcU.gzc_rauxv_tsysU | exact GzCallConcU.gzc_rheap_tsysU
        | exact GzCallConcU.gzc_sched_apart_tsysU | exact GzCallConcU.gzc_sched_dstateU
        | exact GzCallConcU.gzc_tsys_belowU | exact GzCallConcU.gzc_rheap_posU
        | exact GzCallConcU.gzc_rclient_monoU | exact GzCallConcU.gzc_rpres_blkU
        | exact GzRpresLawsU.gz_tls_belowU | exact GzRpresLawsU.gz_rheap_tls_U
        | exact LibBlkMap.bmap_In | exact GzBmapLawsInstP.rheap_nodup_U
        | exact GzBmapHead.gz_bmap_head_bmap | exact GzRheapApartU.gz_rheap_imgU
        | exact GzHeapRdLawsU.gz_rheap_al16U | exact GzHeapRdLawsU.gz_rheap_rd_upto8U
        | exact GzSspLawU.gzc_rheap_sspU | exact GzCstoreU.gz_rclient_blkU
        | exact GzRclientSplitU.gz_rclient_splitU | exact GzGrantInst.gz_grant_unkeptU
        | exact GzRpresFreshU.gz_rpres_restrictU | exact GzRpresFreshU.gz_rclient_freshU
        | exact GzCalleeFSU.malloc_spec_zSUF | exact GzCalleeFSU.free_spec_zSUF
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_open.tramp_sys_openSU_spec | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_fcntl.tramp_sys_fcntlSU_spec
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
        | solve [bound] ].

Lemma inner_link strings : Inner.contract (InnerUbsan.image strings 8256).
Proof.
  apply InnerUbsan.lift.
  eapply GzOpenWalkU.gz_open_walkU with (TMALLOC_STACK_SU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RMALLOC_STACK)
    (FREE_STACK_SU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK); open_law.
Qed.

Definition gz_open_U strings := InnerUbsan.lower strings 8256 (inner_link strings).

Definition open_limit (byfd : bool) : Z := if byfd then 8288 else 8256.

Theorem open_link F LA k :
    GzipOpen.Spec.contract (GzipOpen.Ubsan.image F LA (open_limit k) k).
Proof.
  apply GzipOpen.Ubsan.lift. destruct k.
  - unfold GzipOpen.Ubsan.native, GzipOpen.Ubsan.descriptor, open_limit. cbn iota.
    eapply GzDopenPfU.gzdopen_walkU with (GZOPEN_STACK_SU := 8256)
      (TMALLOC_STACK_SU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RMALLOC_STACK)
      (FREE_STACK_SU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK);
      first [exact gz_open_U | open_law].
  - apply ClosedArmsU235Wrap.gzopen_of_gz_openU. apply gz_open_U.
Qed.

Definition open_entry F LA k :=
  GzipOpen.Ubsan.lower F LA (open_limit k) k (open_link F LA k).

Local Ltac site_law := first [repkit | exact ClosedArmsU27.def_kill_U
  | exact ClosedArmsU27.inf_kill_U | exact ClosedArmsU27.gz_kill_U
  | exact GzCloseRunNoWfPf.gzclose_run_nowf_pf | solve [bound]].

Lemma arm_35_U : ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 35%N.
Proof.
  apply AsmArmsU_35.arm_35_U. eapply ClosedArmsU235Site.gzopen_siteOSU_proof;
    first [site_law | intros F LA; exact (open_entry F LA false)].
Qed.

Lemma arm_36_U : ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 36%N.
Proof.
  apply AsmArmsU_36.arm_36_U.
  - exact (LR_FD_RANGE_PU.lr_fd_range_okSU SDEF SINF TREP TFP).
  - eapply gzdopen_siteOSU_proof.gzdopen_siteOSU_proof;
      first [site_law | intros F LA; exact (open_entry F LA true)].
Qed.
End OpenArms.
