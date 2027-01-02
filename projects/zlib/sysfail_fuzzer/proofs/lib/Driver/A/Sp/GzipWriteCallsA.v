(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA
  GzWriteSA TrampSysStmt2SA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ShadowA LocPin0InstSA GzCallA GzCallInstRtSA F_tramp_sys_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompDLoopSA GzipDirectErrorA GzipWriteLoopA GzipWriteErrorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require StrCntCloseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation depths f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation stack := (depths GzWriteSA.GZCOMP_DEPTH_A).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [split; apply Z.leb_le; reflexivity]].
  Lemma sys_shadow : forall m : word -> option byte, GzCallInstSA.gzc_glob_shzA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0 DASImg.psegsAS m
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent
     - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Proof.
  intros m G.
  destruct (GlobShzTopSA.gs_spineTopSA m G) as [ST _]. unfold ArmStmtSA.glob_stat_shzSA in ST.
  destruct ST as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
  first [exact E|exact (proj1 E)].
Qed.

  Import ListNotations.
  Lemma error_cells L R st blocks m :
    GzCallInstSA.gzc_AHEAPA AI L R st blocks m -> GzCallInstSA.gzc_rt_cellsA m ->
    StrErrorStmtSA.strerror_cellsSA m (Z_to_bv 64 ABase.ATP) (Z_to_bv 64 0) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells DASImg.psegsAS m AddrAS.d__ZN6__asanL11asan_initedE [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].
  Proof.
    intros heap (_ & n & real & offset & _). split.
    - split; [exact real|]. split; [exact offset|]. split.
      + exact (AInstanceFSA.AI_SA_tp16 L R st blocks m heap).
      + apply Z.ltb_lt. reflexivity.
    - pose proof (AMalloc_iface.AI_rtcells AI L R st blocks m heap) as cells.
      destruct cells as (_ & _ & _ & _ & _ & _ & init & _). exact init.
  Qed.

  Local Ltac bind_law law :=
    first [solve [eapply law with (AI := AI); boundary] |solve [eapply law; boundary]].

  #[local] Abbreviation write_laws f := (f
    ltac:(bind_law GzCallInstSA.gzc_sys_pre_lawA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_below_lawA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_off_xsysA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_wrA)
    ltac:(bind_law GzCallInstSA.gzc_rauxv_wrA)
    ltac:(bind_law GzCallInstSA.gzc_sched_wrA)
    ltac:(bind_law GzCallInstSA.gzc_sys_wrA)
    ltac:(bind_law GzCallInstSA.gzc_errno_wrA)
    ltac:(bind_law GzCallInstSA.gzc_rt_wrA)
    ltac:(bind_law GzCallInstSA.gzc_glob_wrA)
    ltac:(bind_law GzCallInstSA.gzc_stksh_wrA)
    ltac:(bind_law GzCallInstSA.gzc_apres_wr_lawA)
    ltac:(bind_law GzCallInstSA.gzc_apres_transA)
    ltac:(bind_law GzCallInstSA.gzc_apres_monoA)
    ltac:(bind_law GzCallInstSA.gzc_sched_tA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_swrA)
    ltac:(bind_law GzCallInstSA.gzc_rauxv_swrA)
    ltac:(bind_law GzCallInstSA.gzc_sched_swrA)
    ltac:(bind_law GzCallInstSA.gzc_rt_swrA)
    ltac:(bind_law GzCallInstSA.gzc_glob_swrA)
    ltac:(bind_law GzCallInstSA.gzc_stksh_swrA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_imemA)
    ltac:(bind_law GzCallInstSA.gzc_sys_winA)
    ltac:(bind_law GzCallInstRtSA.gzc_rt_cells_lawA)
    ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    ltac:(bind_law GzCallInstSA.gzc_errno_shzA)
    ltac:(bind_law GzCallInstSA.gzc_errno_amemA)
    ltac:(bind_law GzCallInstSA.gzc_errno_placeA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_off_shadowA)
    GzWDepthBindA.tsw_fit_bindA
    sys_shadow
    ltac:(exact (F_tramp_sys_write.tramp_sys_writeSA_spec rc))
    ltac:(bind_law GzCallInstSA.gzc_sys_fp_rangeA)
    ltac:(first [left; apply Z.leb_le; vm_compute; reflexivity|right; apply Z.leb_le; vm_compute; reflexivity])).

  #[local] Abbreviation system_write f := (write_laws (f ltac:(apply Z.leb_le; vm_compute; reflexivity))).

  #[local] Abbreviation error_prefix f := (f
    ltac:(first [assumption | apply Z.leb_le; vm_compute; reflexivity])
    ltac:(bind_law GzCallInstSA.gzc_pre_frameA)
    ltac:(bind_law GzCallInstSA.gzc_sys_pre_lawA)
    ltac:(bind_law GzCallInstSA.gzc_errno_cell_lawA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_below_lawA)
    ltac:(bind_law GzCallInstSA.gzc_apres_stk_lawA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_off_xsysA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_off_localeA)
    ltac:(bind_law GzCallInstSA.gzc_aheap_wrA)
    ltac:(bind_law GzCallInstSA.gzc_rauxv_wrA)
    ltac:(bind_law GzCallInstSA.gzc_sched_wrA)
    ltac:(bind_law GzCallInstSA.gzc_sys_wrA)
    ltac:(bind_law GzCallInstSA.gzc_errno_wrA)
    ltac:(bind_law GzCallInstSA.gzc_rt_wrA)
    ltac:(bind_law GzCallInstSA.gzc_glob_wrA)
    ltac:(bind_law GzCallInstSA.gzc_stksh_wrA)
    ltac:(bind_law GzCallInstSA.gzc_apres_wr_lawA)
    ltac:(bind_law GzCallInstSA.gzc_apres_transA)
    ltac:(bind_law GzCallInstSA.gzc_apres_monoA)
    ltac:(bind_law GzCallInstSA.gzc_apres_listA)
    ltac:(bind_law GzCallInstSA.gzc_sys_nextA)
    ltac:(bind_law GzCallInstSA.gzc_errno_nextA)
    ltac:(bind_law GzCallInstSA.gzc_locpin_apresA)
    ltac:(eapply LocPin0InstSA.gzc_locpin0_apresA with (AI := AI); region)
    GzVprintfTopLawsA.gzv_top_locpin_xsysA
    ltac:(bind_law GzCallInstSA.gzc_errno_zapartA)
    ltac:(intros; reflexivity)
    ltac:(bind_law GzCallInstSA.gzc_errno_shzA)
    ltac:(bind_law GzCallInstSA.gzc_errno_amemA)
    ltac:(bind_law GzCallInstSA.gzc_errno_placeA)).

  #[local] Abbreviation error_suffix f := (f
    GzWDepthBindA.str_fit_bindA
    ltac:(reflexivity)
    ltac:(reflexivity)
    error_cells
    ltac:(repeat split; apply Z.leb_le; vm_compute; reflexivity)
    StrCntCloseSA.gzc_strcnt_keep_AI_SA
    ltac:(bind_law GzCallInstSA.gzc_aheap_above_imgA)).

  Definition direct_loop (T : Z) :=
    system_write ((depths (base (@GzCompDLoopSA.gzca_dloopA rc))) stack T).
  Definition direct_error (T : Z) :=
    error_suffix (error_prefix ((depths (base (@GzipDirectErrorA.gzca_werr_preA rc) AciLocaleSA.LOCP_SA)) stack T)).
  Lemma stack_bound : (0 <= GzStackDepthsSA.DEFL_STACK_SA <= GzStackDepthsSA.DEFL_STACK_SA)%Z.
  Proof. split; apply Z.leb_le; reflexivity. Qed.

  Definition write_at (D T : Z) (fits : (depths GzWriteSA.GZCOMP_NOREC_DEPTH_A <= D)%Z) :=
    write_laws ((depths (base (@GzipWriteLoopA.gzca_wloopA rc))) GzStackDepthsSA.DEFL_STACK_SA
      GzStackDepthsSA.DEFL_STACK_SA stack_bound stack_bound D T fits).
  Definition write_loop (T : Z) := write_at stack T ltac:(apply Z.leb_le; vm_compute; reflexivity).
  Definition write_error_at (D T : Z) (fits : (depths GzWriteSA.GZCOMP_NOREC_DEPTH_A <= D)%Z) :=
    error_suffix (error_prefix ((depths (base (@GzipWriteErrorA.gzca_werr_preLA rc) AciLocaleSA.LOCP_SA)) D T) GzWDepthBindA.tsw_fit_bindA).
  Definition write_error (T : Z) := write_error_at stack T ltac:(apply Z.leb_le; vm_compute; reflexivity).
End Branch.
