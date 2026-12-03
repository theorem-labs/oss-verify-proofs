(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzCallConcP GzRepsC GzRocDS GzVprintfS GzVacateS GzWriteS
  GzWriteDS GzWriteAtSc GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzRheapApartP GzRheapWordP GzReadFrameP GzRheapSsp
  GzRpresFreshP GzCstoreP GzFpKeepSP GzFpResultInstP MemmoveClosedS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVprintfPf GzVacatePf GzCompInstP GzWriteAtScg GzZeroCompCloseP
  AstrWordP GzVprintfVsnP Gz_initProofSP GzDinitBridgeSP.
Open Scope Z_scope.

Section GzVprintfTop.
  Context {rc : runConstT}.

   
  Lemma gzv_top_vac : @GzVacateS.gz_vacate_stmtP rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
  Proof.
    exact (@GzVacatePf.gz_vacate_proofP rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
             GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_stk GzCallConcP.gzc_rauxv_frame GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame GzCallConcP.gzc_rheap_pos GzCallConcP.gzc_rheap_hstore GzCallConcP.gzc_rpres_x GzCallConcP.gzc_rauxv_hstore GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rpres_client GzCallConcP.gzc_rclient_above GzCompInstP.inst_bmap_in GzCallConcP.gzc_rpres_trans GzCallConcP.gzc_rpres_weaken GzRpresLawsP.gz_rpres_shiftP GzRpresLawsP.gz_tls_belowP GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok GzCallConcP.gzc_rheap_disj (proj2 (GzWriteAtScg.zcomp_at5S_c_conc GzWriteS.GZCOMP_STACK_S GzWriteS.GZCOMP_TICKS_S) GzZeroCompCloseP.zcomp_at5_c_S) MemmoveClosedS.memmove_closedS).
  Qed.

   
  Theorem gzvprintf_stmtP_top : forall F LA,
    GzVprintfS.gzvprintf_stmtP GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC GzRocDS.GZERROR_STACK_INST_P.
  Proof.
    intros F LA.
    eapply GzVprintfPf.gzvprintf_okP;
      [ exact GzCallConcP.gzc_rheap_below
      | exact GzCallConcP.gzc_sched_frame
      | exact GzCallConcP.gzc_sched_below
      | exact GzCallConcP.gzc_rheap_hstore
      | exact GzCallConcP.gzc_rauxv_hstore
      | exact GzCallConcP.gzc_prelro_hstore
      | exact GzCallConcP.gzc_heap_apart_xsys
      | exact GzCallConcP.gzc_rpres_x
      | exact GzCallConcP.gzc_rpres_client
      | exact GzCallConcP.gzc_rclient_above
      | exact GzCallConcP.gzc_tls_client
      | exact GzCompInstP.inst_rheap_tls
      | exact GzCompInstP.inst_bmap_in
      | exact GzBmapLawsInstP.bmap_lookup_inst
      | exact GzCallConcP.gzc_rheap_frame
      | exact GzCallConcP.gzc_rpres_stk
      | exact GzCallConcP.gzc_rauxv_frame
      | exact GzRpresLawsP.gz_rpres_shiftP
      | exact GzReadFrameP.grf_def_heap_frame_ok
      | exact GzReadFrameP.grf_inf_heap_frame_ok
      | exact GzCallConcP.gzc_rpres_trans
      | exact GzCallConcP.gzc_rpres_weaken
      | exact GzCallConcP.gzc_rpres_list
      | exact GzRpresFreshP.gz_rpres_restrictP
      | exact GzCstoreP.gz_rclient_blkP
      | exact GzCallConcP.gzc_bmap_keep
      | exact GzBmapLawsInstP.rheap_nodup_P
      | exact GzCallConcP.gzc_rheap_disj
      | exact GzCallConcP.gzc_rheap_pos
      | exact GzRheapApartP.gz_rheap_imgP
      | exact GzCallConcP.gzc_prelro_rpres
      | exact GzCallConcP.gzc_rpres_blk
      | exact GzMsgRoKitP.rheap_not_ro_P
      | exact GzRpresFreshP.gz_rclient_freshP
      | exact (GzFpKeepSP.gz_fp_keep_S_of _ GzFpResultInstP.gz_fp_keepP)
      | exact GzVprintfVsnP.gzv_vsn9P
      | exact (GzCompInstP.inst_h_err (GzCallConcP.gzc_str_out F LA) GzRocDS.GZERROR_STACK_INST_P ltac:(vm_compute; first [ discriminate | (intro H; discriminate H) ]))
      | exact gzv_top_vac
      | exact GzReadFrameP.gz_rhinvC_frame
      | exact GzRheapSsp.gz_rheap_sspP
      | exact (Gz_initProofSP.gz_init_proofP (fun _ _ => True) (fun _ _ _ _ => I) (GzCompInstP.inst_h_err (fun _ _ => True) GzWriteDS.GZERROR_DEPTH_P ltac:(vm_compute; first [ discriminate | (intro H; discriminate H) ])) GzDinitBridgeSP.dinit_gz_spec_zSP)
      | exact GzZeroCompCloseP.gz_zero_stmtD_P
      | exact (proj2 (GzWriteAtScg.zcomp_at5S_c_conc GzWriteS.GZCOMP_STACK_S GzWriteS.GZCOMP_TICKS_S) GzZeroCompCloseP.zcomp_at5_c_S)
      | exact GzRheapWordP.gz_rheap_wordP
      | exact AstrWordP.gz_static_wordP
      | exact GzCallConcP.gzc_tsys_below ].
  Qed.
End GzVprintfTop.
