(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzCallConcP GzCallInstS GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS GzReadFrameP GzRepsC GzBmapLawsInstP GzStrErrCalleeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzWriteDS RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP GzMsgRoKitP PSpPresNC GzGrantInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP GzFetchPfP.

#[local] Open Scope Z_scope.

Section GzFetchInstP.
  Context {rc : runConstT}.

  Theorem gz_fetch_instP :
    @GzReadPW2C.gz_look_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_look GzRocDS.GZLOOK_DEPTH_P ->
    @GzReadPW2C.gz_decomp_out_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_decomp GzRocDS.GZDECOMP_DEPTH_P ->
    TrampSysStmt.tramp_sys_read_stmt GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_tramp_sys_read ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_fetch GzRocDS.GZFETCH_DEPTH_P.
  Proof using.
    intros HL HD HT.
    eapply (@GzFetchPfP.gz_fetch_walkP rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
              GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
              GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
              GzRepsC.gz_infrepC).
    all: first
      [ exact HL | exact HD | exact HT
      | exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rauxv_frame
      | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below | exact GzCallConcP.gzc_prelro_frame
      | exact GzRpresLawsP.gz_tls_belowP | exact GzCallConcP.gzc_rpres_stk | exact GzCallConcP.gzc_rheap_hstore
      | exact GzCallConcP.gzc_rpres_x | exact GzCallConcP.gzc_rauxv_hstore | exact GzCallConcP.gzc_heap_apart_xsys
      | exact GzCallConcP.gzc_rpres_trans | exact GzCallConcP.gzc_rpres_weaken | exact GzCallConcP.gzc_rheap_pos
      | exact LibBlkMap.bmap_In
      | exact GzReadFrameP.gz_defrepC_heap_frame | exact GzReadFrameP.gz_infrepC_heap_frame
      | exact PSpPresNC.gz_rpres_nonclientP | exact PSpPresNC.gz_rclient_heapP
      | exact GzCallConcP.gzc_prelro_rpres | exact GzCallConcP.gzc_rpres_client | exact GzCallConcP.gzc_tls_client
      | exact GzCallConcP.gzc_rpres_list | exact GzCallConcP.gzc_bmap_keep | exact GzBmapLawsInstP.rheap_nodup_P
      | exact GzCallConcP.gzc_rheap_disj | exact GzGrantInst.gz_grant_unkeptP | exact GzBmapLawsInstP.lbl_named_inst
      | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzCallConcP.gzc_rclient_above
      | exact GzRpresLawsP.gz_rheap_tls_P
      | exact GzCallConcP.gzc_rheap_tsys | exact GzCallConcP.gzc_rauxv_tsys | exact GzCallConcP.gzc_sched_apart_tsys
      | exact GzCallConcP.gzc_sched_dstate | exact GzCallConcP.gzc_tsys_below
      | exact GzMsgRoKitP.rheap_not_ro_P
      | exact GzStrErrCalleeP.strerror_gz_spec_S_P
      | match goal with |- _ = GzReadPW2.GZFETCH_TICKS_W => reflexivity end
      | idtac ].
    all: first [ apply Z.leb_le; vm_compute; reflexivity | idtac ].
    all: first [ eapply GzErrorSpecDP.gz_error_spec_s_stmtD_P | idtac ].
    all: first [ apply Z.leb_le; vm_compute; reflexivity
               | exact strlen_spec_r2_proof.strlen_spec_r2 | exact RF_mallocE.rmalloc_spec_e
               | exact SnprintfDynSL_proof.snprintf_dyn_proofSL | exact RF_freeE.rfree_spec_e ].
  Qed.
End GzFetchInstP.
