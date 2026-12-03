(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedCloseSpecA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipPositiveCloseA.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateS GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdEndZcA A_deStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LayoutA GzWriteSA GzStackDepthsSA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzCloseFullSA
  GzRepsCA GzRepsCellsA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCloseRInstA PinnedCloseWriterA PinnedDispatchA GzDEndA GzVprintfTopLawsA GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzRhinvCA DriverCloseDepthA.
Import ListNotations.
Local Open Scope Z_scope.

Section Close.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation spec f := (base f resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    DriverCloseDepthA.depth AciLocaleSA.LOCP_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac trace :=
    let L := fresh in let ok := fresh in intros L ok; repeat split;
    apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Local Ltac law :=
    first [exact DriverGzipCloseA.reader_buffers |exact GzRepsCellsA.gz_infrepCA_zcells
      |exact GzRepsCKeepA.gz_infrepCA_keepA |exact AInstanceFSA.AI_SA_tp16
      |exact GlobalShadowA.gs_frame_AI_SA |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [region] |solve [split; region]
      |solve [trace] |solve [vm_compute; repeat split; discriminate]].
  Theorem reader : spec (@PinnedCloseSpecA.gzclose_r_spec_sA_stmt rc).
  Proof.
    intros until B. intros arg positive mode pinned pre. eapply (DriverGzipCloseA.reader resv);
      first [exact (proj1 pinned) |eassumption].
  Qed.
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  Definition compress := @GzipPositiveCloseA.remaining rc resv.
  Definition initialize := write_spec (@GzWriteSA.gz_init_stmtA rc)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA.

  Lemma deflate_rows : GzDEndA.GZA_DE_ROWS ArmStmtSA.atraces_okA.
  Proof.
    intros L ok. cbn [A_deStmtS.ade_ras app]. repeat constructor;
      apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Qed.

  Theorem writer : compress -> initialize -> spec (@PinnedCloseSpecA.gzclose_w_spec_sA_stmt rc).
  Proof.
    intros comp init. destruct (GzipPositiveCloseA.complete resv comp) as [write buffered]. apply PinnedCloseWriterA.gzclose_w_instA;
      first [exact GzipPrintShadowA.prefix_client |exact write |exact buffered |exact init |exact deflate_rows |exact DriverGzipCloseA.writer_cells |exact GzRepsCKeepA.gz_defrepCA_keepA |law].
  Qed.

  Theorem close : compress -> initialize -> spec (@PinnedCloseSpecA.gzclose_spec_sA_stmt rc).
  Proof.
    intros comp init. apply PinnedDispatchA.gzclose_of_r_wA.
    - apply GzCallInstSA.gzc_sys_pre_lawA.
    - apply GzCallInstSA.gzc_aheap_below_lawA.
    - apply GzCallInstSA.gzc_aheap_fp_lawA.
    - apply GzCallInstSA.gzc_rt_shbase_lawA.
    - apply GzCallInstSA.gzc_pre_frameA; law.
    - apply GzipRuntimePinA.across_stack; apply LocPin0InstSA.gzc_locpin0_frameA; law.
    - apply GzCallInstSA.gzc_apres_stk_lawA.
    - apply GzCallInstSA.gzc_apres_transA.
    - apply GzStateKeepA.gz_defrep_frame_of_keepA. exact GzRepsCKeepA.gz_defrepCA_keepA.
    - apply GzStateKeepA.gz_infrep_frame_of_keepA. exact GzRepsCKeepA.gz_infrepCA_keepA.
    - intros. assumption.
    - apply Z.leb_le. reflexivity.
    - exact reader.
    - exact (writer comp init).
  Qed.
End Close.
