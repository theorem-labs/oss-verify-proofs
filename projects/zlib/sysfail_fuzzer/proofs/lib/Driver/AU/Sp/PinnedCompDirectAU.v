(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU PinnedWriteAtAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU PinnedCompGuardAU.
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
  Definition already_direct (g : GzStateS.gzst) :=
    GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g <> 0 /\ GzStateS.gz_avail_in g = 0.

  Theorem direct (T : Z) : compression (@PinnedCompGuardAU.guarded rc) T already_direct.
  Proof.
    intros until B. intros [size [direct empty]] input flush_word flush_ok handle bytes external allowed origin locale pre.
    eapply (@GzipCompEntryAU.gzcm_comp_dirA0AU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
      GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
      GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
    - apply GzCallInstSAU.gzc_pre_frameA; boundary.
    - apply GzCallInstSAU.gzc_sys_pre_lawA.
    - apply GzCallInstSAU.gzc_errno_cell_lawA.
    - apply GzCallInstSAU.gzc_aheap_below_lawA.
    - apply GzCallInstSAU.gzc_aheap_fp_lawA.
    - apply GzCallInstSAU.gzc_apres_stk_lawA.
    - apply GzCallInstSAU.gzc_rt_shbase_lawA.
    - apply GzCallInstSAU.gzc_aheap_above_imgA.
    - apply GzLeafKeepAU.gz_defrep_frame_of_keepA. exact GzRepsCKeepAU.gz_defrepCA_keepA.
    - apply GzLeafKeepAU.gz_infrep_frame_of_keepA. exact GzRepsCKeepAU.gz_infrepCA_keepA.
    - apply Z.leb_le. reflexivity.
    - exact input.
    - exact handle.
    - exact pre.
    - exact size.
    - exact direct.
    - exact empty.
  Qed.
  Lemma direct_dec g : {already_direct g} + {~ already_direct g}.
  Proof.
    unfold already_direct.
    destruct (Z.eq_dec (GzStateS.gz_size g) 0), (Z.eq_dec (GzStateS.gz_direct g) 0),
      (Z.eq_dec (GzStateS.gz_avail_in g) 0); tauto.
  Qed.

  Definition remaining :=
    compression (@PinnedCompGuardAU.guarded rc) 8 (fun g => ~ already_direct g) /\
    compression (@PinnedCompGuardAU.guarded rc) 7 (fun g => GzStateS.gz_size g <> 0 /\ ~ already_direct g).

  Lemma complete : remaining -> compression (@PinnedWriteAtAU.zcomp_atAU rc) 8 /\
                               compression (@PinnedWriteAtAU.zcomp_atAU_bufs rc) 7.
  Proof.
    intros [full buffered]. split; intros until B; intros; destruct (direct_dec g) as [done|other].
    - eapply (direct 8); first [eassumption |now apply GzWriteSAU.gz_whandle_whandle_cAU].
    - eapply full; first [eassumption |now apply GzWriteSAU.gz_whandle_whandle_cAU].
    - eapply (direct 7); first [eassumption |now apply GzWriteSAU.gz_whandle_whandle_cAU].
    - eapply buffered; first [eassumption |split; assumption |now apply GzWriteSAU.gz_whandle_whandle_cAU].
  Qed.
End Branch.
