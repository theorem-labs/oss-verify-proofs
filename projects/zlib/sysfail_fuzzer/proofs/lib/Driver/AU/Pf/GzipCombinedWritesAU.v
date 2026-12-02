(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA GzCallInstRtSAU F_tramp_sys_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCombinedLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Local Open Scope Z_scope.

Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [split; apply Z.leb_le; reflexivity]].
  Lemma sys_shadow : forall m : word -> option byte, GzCallInstSAU.gzc_glob_shzA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 DAUSImg.psegsAUS m
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent
     - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Proof.
  intros m G.
  destruct (GlobShzTopSAU.gs_spineTopSAU m G) as [ST _]. unfold ArmStmtSAU.glob_stat_shzSAU in ST.
  destruct ST as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
  first [exact E|exact (proj1 E)].
Qed.

  Import ListNotations.
  Local Ltac bind_law law :=
    first [solve [eapply law with (AI := AI); boundary] |solve [eapply law; boundary]].

  #[local] Abbreviation write_laws f := (f
    ltac:(bind_law GzCallInstSAU.gzc_sys_pre_lawA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_below_lawA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_off_xsysA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_rauxv_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_sched_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_sys_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_errno_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_rt_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_glob_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_stksh_wrA)
    ltac:(bind_law GzCallInstSAU.gzc_apres_wr_lawA)
    ltac:(bind_law GzCallInstSAU.gzc_apres_transA)
    ltac:(bind_law GzCallInstSAU.gzc_apres_monoA)
    ltac:(bind_law GzCallInstSAU.gzc_sched_tA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_rauxv_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_sched_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_rt_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_glob_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_stksh_swrA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_imemA)
    ltac:(bind_law GzCallInstSAU.gzc_sys_winA)
    ltac:(bind_law GzCallInstRtSAU.gzc_rt_cells_lawA)
    ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    ltac:(bind_law GzCallInstSAU.gzc_errno_shzA)
    ltac:(bind_law GzCallInstSAU.gzc_errno_amemA)
    ltac:(bind_law GzCallInstSAU.gzc_errno_placeA)
    ltac:(bind_law GzCallInstSAU.gzc_aheap_off_shadowA)
    ltac:(apply Z.le_refl)
    sys_shadow
    ltac:(exact (F_tramp_sys_write.tramp_sys_writeSAU_spec rc))
    ltac:(bind_law GzCallInstSAU.gzc_sys_fp_rangeA)
    ltac:(first [left; apply Z.leb_le; vm_compute; reflexivity|right; apply Z.leb_le; vm_compute; reflexivity])).

  #[local] Abbreviation system_write f := (write_laws (f ltac:(apply Z.leb_le; vm_compute; reflexivity))).

  Definition direct_loop T := system_write ((bind_depth (base (@GzipCombinedLoopAU.gzca_dloopA rc)))
                          (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU) T).
End Branch.
