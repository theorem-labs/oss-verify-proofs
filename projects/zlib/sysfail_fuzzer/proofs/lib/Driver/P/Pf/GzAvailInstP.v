(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzCallConcP GzCallInstS GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS GzReadFrameP GzRepsC GzBmapLawsInstP GzStrErrCalleeP GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzWriteDS RF_mallocE RF_freeE F_tramp_sys_read.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP GzAvailPfP.

#[local] Open Scope Z_scope.

Section GzAvailInstP.
  Context {rc : runConstT}.

  Theorem gz_avail_instP :
    @GzReadPW2C.gz_avail_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_avail GzRocDS.GZAVAIL_DEPTH_P.
  Proof using.
    eapply (@GzAvailPfP.gz_avail_walkP rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
              GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
              GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
              GzRepsC.gz_infrepC GzRocDS.GZAVAIL_DEPTH_P).
    all: first
      [ exact F_tramp_sys_read.tramp_sys_read_spec
      | exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rauxv_frame
      | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below | exact GzCallConcP.gzc_prelro_frame
      | exact GzCallInstS.gz_prelro_frameS_arm
      | exact GzRpresLawsP.gz_tls_belowP | exact GzCallConcP.gzc_rpres_stk | exact GzCallConcP.gzc_rheap_hstore
      | exact GzCallConcP.gzc_rpres_x | exact GzCallConcP.gzc_rauxv_hstore | exact GzCallConcP.gzc_heap_apart_xsys
      | exact GzCallConcP.gzc_rpres_trans | exact GzCallConcP.gzc_rpres_weaken | exact GzCallConcP.gzc_rheap_pos
      | exact GzRpresLawsP.gz_rpres_trans_P | exact GzRpresLawsP.gz_rpres_weaken_P
      | exact LibBlkMap.bmap_In
      | exact GzReadFrameP.gz_defrepC_heap_frame | exact GzReadFrameP.gz_infrepC_heap_frame
      | exact GzCallConcP.gzc_prelro_rpres | exact GzCallConcP.gzc_rpres_client | exact GzCallConcP.gzc_tls_client
      | exact GzRpresLawsP.gz_prelro_rpresP | exact GzRpresLawsP.gz_rpres_clientP | exact GzRpresLawsP.gz_tls_clientP
      | exact GzCallConcP.gzc_rpres_list | exact GzCallConcP.gzc_bmap_keep | exact GzBmapLawsInstP.rheap_nodup_P
      | exact GzCallConcP.gzc_rheap_disj | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzCallConcP.gzc_rclient_above
      | exact GzRpresLawsP.gz_rclient_aboveP | exact GzRpresLawsP.gz_rheap_tls_P | exact GzCstoreP.gz_rclient_blkP
      | exact GzCallConcP.gzc_rheap_tsys | exact GzCallConcP.gzc_rauxv_tsys | exact GzCallConcP.gzc_sched_apart_tsys
      | exact GzCallConcP.gzc_sched_dstate | exact GzCallConcP.gzc_tsys_below
      | exact GzMsgRoKitP.rheap_not_ro_P
      | exact GzStrErrCalleeP.strerror_gz_spec_S_P
      | idtac ].
    all: first [ apply Z.leb_le; vm_compute; reflexivity | idtac ].
    all: first [ eapply GzErrorSpecDP.gz_error_spec_s_stmtD_P | idtac ].
    all: first [ apply Z.leb_le; vm_compute; reflexivity
               | exact strlen_spec_r2_proof.strlen_spec_r2 | exact RF_mallocE.rmalloc_spec_e
               | exact SnprintfDynSL_proof.snprintf_dyn_proofSL | exact RF_freeE.rfree_spec_e ].
  Qed.
End GzAvailInstP.
