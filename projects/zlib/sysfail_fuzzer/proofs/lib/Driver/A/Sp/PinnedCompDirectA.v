(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA
  GzStateKeepA GzWriteSA PinnedWriteAtA TrampSysStmt2SA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipCompEntryA PinnedCompGuardA.
Local Open Scope Z_scope.

Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [split; apply Z.leb_le; reflexivity]].
  Definition already_direct (g : GzStateS.gzst) :=
    GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g <> 0 /\ GzStateS.gz_avail_in g = 0.

  Theorem direct (T : Z) : compression (@PinnedCompGuardA.guarded rc) T already_direct.
  Proof.
    intros until B. intros [size [direct empty]] input flush_word flush_ok handle bytes external allowed origin locale pre.
    eapply (@GzipCompEntryA.gzcm_comp_dirA0A rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA
      GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv
      GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
    - apply GzCallInstSA.gzc_pre_frameA; boundary.
    - apply GzCallInstSA.gzc_sys_pre_lawA.
    - apply GzCallInstSA.gzc_errno_cell_lawA.
    - apply GzCallInstSA.gzc_aheap_below_lawA.
    - apply GzCallInstSA.gzc_aheap_fp_lawA.
    - apply GzCallInstSA.gzc_apres_stk_lawA.
    - apply GzCallInstSA.gzc_rt_shbase_lawA.
    - apply GzCallInstSA.gzc_aheap_above_imgA.
    - apply GzStateKeepA.gz_defrep_frame_of_keepA. exact GzRepsCKeepA.gz_defrepCA_keepA.
    - apply GzStateKeepA.gz_infrep_frame_of_keepA. exact GzRepsCKeepA.gz_infrepCA_keepA.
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
    compression (@PinnedCompGuardA.guarded rc) 8 (fun g => ~ already_direct g) /\
    compression (@PinnedCompGuardA.guarded rc) 7 (fun g => GzStateS.gz_size g <> 0 /\ ~ already_direct g).

  Lemma complete : remaining -> compression (@PinnedWriteA.gz_comp_stmtA rc) 8 /\
                               compression (@PinnedWriteAtA.gz_comp_bufs_stmtA rc) 7.
  Proof.
    intros [full buffered]. split; intros until B; intros; destruct (direct_dec g) as [done|other].
    - eapply (direct 8); eassumption.
    - eapply full; eassumption.
    - eapply (direct 7); eassumption.
    - eapply buffered; first [eassumption |split; assumption].
  Qed.
End Branch.
