(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem MState Arr Image ZBridge Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU RTlsA GzCallAU GzCallInstSAU GzDeflInitCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA ZcHkStmtAE ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobTabsSAU GzipInitWindowA ShadowKitA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma version m (ver : Z) : shz psegsAUS m ver 1 ->
  exists r, u8ro psegsAUS m (shadow_of ver) [Z_to_bv 8 r] /\ addr_ok ver r /\ 0 <= r < 256.
Proof.
  intros (r & last & bytes). assert (nshz ver 1 = 1%nat) as one.
  { unfold nshz. replace (ver + 1 - 1) with ver by lia. now rewrite Z.sub_diag. }
  unfold shz_bytes in bytes. rewrite one in bytes. exists r. split; [exact bytes|].
  unfold shz_last_ok in last. replace (ver + 1 - 1) with ver in last by lia.
  split; [exact last|destruct last as [->|[? ?]]; lia].
Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation wz := (Z_to_bv 64).
  Definition pre := @GzDeflInitCallSAU.cpreA rc (GzCallInstSAU.gzc_AHEAPA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
    GzStackDepthsSA.DEFL_STACK_SA GzDeflInitCallSAU.GZ_DEFLATEINIT2_TICKS_AU.
  Local Lemma clients : A_hookStmt.hook_ciA (AMalloc_iface.aci AI).
  Proof.
    unfold A_hookStmt.hook_ciA. repeat split; rewrite AInstanceFSAU.AI_SA_aci;
      apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Qed.
  Local Ltac rows :=
    let L := fresh in let ok := fresh in intros L ok; repeat constructor;
      apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity | right].
  Local Lemma alloc_rows : forall L, ArmStmtSAU.atraces_okA L ->
    Forall (fun r => In [ABase.AMALLOC_PC; r] (ABase.al_U L)) ZcStmtA.ZC_DMALLOCS.
  Proof. rows. Qed.
  Local Lemma free_rows : forall L, ArmStmtSAU.atraces_okA L ->
    Forall (fun r => In [ABase.AFREE_PC; r] (ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS.
  Proof. rows. Qed.

  Theorem run (native : ZcHkStmtAE.deflateInit2_zcA_e AI resv)
      ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc L RNG m st d LB LBL FK pv level strategy ver lo B j0 j1 :
    rw_cells psegsAUS m pv (ZcHkStmtA.zc_strm0A j0 j1) -> pv mod 8 = 0 -> 0 < pv ->
    (exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= pv /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    AddrAUS.img_lo <= ver -> ver < AddrAUS.img_hi -> bytes_at psegsAUS m ver [Z_to_bv 8 49] -> shz psegsAUS m ver 1 ->
    DeflPremA.dcfg_okA m -> pre L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (zliftD (amallocD resv) afreeD req_zc G0
      (fun hk => Deflate.deflateInit2_m hk (ZIface.mkZCall [] 0 ZIface.zstrm0) level ZIface.Z_DEFLATED 31 8 strategy) d) st
      (ZcHkStmtAE.d2z_postA_e AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d st LB LBL FK lo pv m
        level 31 8 strategy (wz (DslZlibS.zt_errno (d_t d))) FR)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz 31) (wz 8) (wz strategy) (wz ver) (wz 112)
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflateInit2_) fc None m (seg_rom psegsAUS)).
  Proof.
    intros cells aligned pos (k & old & low & high) lr sr vi ve byte shadow cfg (p & x).
    destruct p as (heap & rel & nd & aux & bound & (sys & stack & room & _) & (err & _) & schedule & atop & inv & rt & gl &
      sz & sw & (fs & fss & fi & fis) & _).
    destruct x as (tls & s16 & ra2 & flags & slim & _ & sched & alloc & budget & config & ids & top & traces & reserved).
    assert (listed : In (ArmStmtSAU.to_ablock k) (GzCallAU.gz_blocksA LB LBL FK)).
    { apply in_or_app; left. now apply in_map. }
    destruct (GzipInitWindowA.window AI L RNG (psa_m st) _ m k pv heap listed low high pos aligned)
      as (above & below & range & zero & data & fshadow & slice).
    destruct (GlobTabsSAU.glob_tabsSAU AI L RNG _ _ m heap gl) as (table & _ & checks).
    subst tp. eapply (native L RNG d st LB LBL FK m ra sp gp _ t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv level 31 8 strategy ver j0 j1); try eassumption.
    all: try first [exact clients |exact (alloc_rows L traces) |exact (free_rows L traces) |exact (version m ver shadow)
      |exact (proj1 rt) |solve [exists (ArmStmtSAU.to_ablock k); exact (conj listed (conj low high))]
      |solve [rewrite <- GzCallInstSAU.gzc_RATPA_eq; reflexivity]
      |solve [eapply ShadowKitA.shz0_sub; [| | | | |exact sz]; unfold GzStackDepthsSA.DEFL_STACK_SA, A_d2wStmt.D2W_STACK_A in *; lia]
      |solve [pose proof (@ATOP_range rc); unfold GzCallAU.GZA_PAGE, HIGHMEM_LO, ATOP_MIN, ATOP_MAX, GzStackDepthsSA.DEFL_STACK_SA,
        A_d2wStmt.D2W_LO_A, ABase.AFREE_STACK, A_d2wStmt.D2W_TICKS, GzDeflInitCallSAU.GZ_DEFLATEINIT2_TICKS_AU in *; lia]].
    - unfold stk_shz0 in sz |- *. change (shz0 psegsAUS m (bv_unsigned sp - 45056) 45056) in sz.
      change (shz0 psegsAUS m (bv_unsigned sp - 8192) 8192).
      eapply ShadowKitA.shz0_sub; [| | | | |exact sz]; change (lo <= bv_unsigned sp - 45056) in room;
        pose proof (proj1 stack); lia.
    - change (pv + 112 <= lo). unfold GzCallAU.GZA_PAGE in atop. lia.
  Qed.
End Walk.
