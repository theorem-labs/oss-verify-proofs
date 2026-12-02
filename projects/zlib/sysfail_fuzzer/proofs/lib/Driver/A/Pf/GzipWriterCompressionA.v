(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipPositiveCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialDispatchA GzipInitialTransportA GzipInitialCompressedA GzipClearFinishA GzipPendingFinishA GzipInputCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseNullSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA PinnedWriteA PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectSuccessA GzipPositiveGuardA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedCompDirectA.
Local Open Scope Z_scope.

Section Compression.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => GzipDirectSuccessA.NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).

  #[local] Abbreviation depth := (GzWriteSA.GZCOMP_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  Lemma pending : GzipInitialDispatchA.pending_site resv depth 1.
  Proof. apply GzipPendingFinishA.pending; apply Z.leb_le; reflexivity. Qed.

  Lemma initialized T : 1 <= T -> compression (@GzipPositiveGuardA.guarded rc) T
    (fun g _ _ => GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g = 0).
  Proof.
    intros ticks. intros until B.
    intros [size direct] pointer signed flags handle bytes external allowed origin pin pre.
    assert (a0 = Mem.wa p) by (rewrite <-pointer; symmetry; apply GzipCompEntryA.gzcm_wz_unsignedA).
    assert (a1 = Mem.wa flush) by (rewrite <-signed; symmetry; apply GzErrorCaseNullSA.gea_wz_signedA).
    subst a0 a1.
    apply (GzipInitialDispatchA.initialized resv depth T AL RNG LB LBL FK lo B m st d g p flush ext ra sp gp tp
      t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc).
    - apply GzipClearFinishA.clear; [apply Z.leb_le; reflexivity|exact ticks].
    - exact (GzipClearFinishA.pending_budget resv depth T ticks pending).
    - apply Z.leb_le; reflexivity.
    - exact size.
    - exact direct.
    - exact flags.
    - exact pre.
    - exact pin.
    - exact handle.
    - exact (GzipInputCursorA.entry AL RNG m d LB LBL FK sp tp p g ext bytes origin).
  Qed.

  Theorem remaining : GzipPositiveCloseA.remaining resv.
  Proof.
    apply (GzipInitialCompressedA.remaining resv).
    - apply (GzipInitialTransportA.normalize resv), (GzipInitialDispatchA.fresh resv); [|exact pending].
      apply GzipClearFinishA.clear; apply Z.leb_le; reflexivity.
    - apply initialized; lia.
    - apply initialized; lia.
  Qed.

  Definition complete := GzipPositiveCloseA.complete resv remaining.
  Definition buffered := proj2 complete.
  Definition writer := proj1 complete.
End Compression.
