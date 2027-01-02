(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipPositiveCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialDispatchAU GzipInitialTransportAU GzipInitialCompressedAU GzipClearFinishAU GzipPendingFinishAU GzipInputCursorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseNullSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPositiveGuardAU GzipDirectSuccessAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedCompDirectAU.
Local Open Scope Z_scope.

Section Compression.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => GzipDirectSuccessAU.NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  #[local] Abbreviation depth := (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU).
  Lemma pending : GzipInitialDispatchAU.pending_site resv depth 1.
  Proof. apply GzipPendingFinishAU.pending; apply Z.leb_le; reflexivity. Qed.

  Lemma initialized T : 1 <= T -> compression (@GzipPositiveGuardAU.guarded rc) T
    (fun g _ _ => GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g = 0).
  Proof.
    intros ticks. intros until B.
    intros [size direct] pointer signed flags handle bytes external allowed origin pin pre.
    assert (a0 = Mem.wa p) by (rewrite <-pointer; symmetry; apply GzipCompEntryAU.gzcm_wz_unsignedAU).
    assert (a1 = Mem.wa flush) by (rewrite <-signed; symmetry; apply GzErrorCaseNullSA.gea_wz_signedA).
    subst a0 a1.
    apply (GzipInitialDispatchAU.initialized resv depth T AL RNG LB LBL FK lo B m st d g p flush ext ra sp gp tp
      t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc).
    - apply GzipClearFinishAU.clear; [apply Z.leb_le; reflexivity|exact ticks].
    - exact (GzipClearFinishAU.pending_budget resv depth T ticks pending).
    - apply Z.leb_le; reflexivity.
    - exact size.
    - exact direct.
    - exact flags.
    - exact pre.
    - exact pin.
    - exact handle.
    - exact (GzipInputCursorAU.entry AL RNG m d LB LBL FK sp tp p g ext bytes origin).
  Qed.

  Theorem remaining : GzipPositiveCloseAU.remaining resv.
  Proof.
    apply (GzipInitialCompressedAU.remaining resv).
    - apply (GzipInitialTransportAU.normalize resv), (GzipInitialDispatchAU.fresh resv); [|exact pending].
      apply GzipClearFinishAU.clear; apply Z.leb_le; reflexivity.
    - apply initialized; lia.
    - apply initialized; lia.
  Qed.

  Definition complete := GzipPositiveCloseAU.complete resv remaining.
  Definition buffered := proj2 complete.
  Definition writer := GzipPositiveCloseAU.writer_compression resv remaining.
End Compression.
