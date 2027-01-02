(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzCallConcP GzRdOpsP GzRepsC GzRocDS GzWriteDS
  GzReadFrameP GzBmapLawsInstP RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP PSpPresNC GzGrantInst GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcTopP GzErrorSpecDP GzLookInstP GzReadClose2P.
#[local] Open Scope Z_scope.

Theorem gzungetc_top_C {rc : runConstT} :
  @GzRdOpsP.gzungetc_stmtWRK rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
    GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzungetc
    GzRocDS.GZUNGETC_DEPTH_P.
Proof.
  pose proof GzRocDS.gzungetc_depth_instP as (_ & DL & DE & DF).
  unfold GzRocDS.GZUNGETC_FRAME_P in DL, DE, DF.
  assert (VL : 0 <= GzRocDS.GZLOOK_DEPTH_P) by (apply Z.leb_le; vm_compute; reflexivity).
  eapply (@GzUngetcTopP.gzungetc_top rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
            GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
            GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC
            GzRocDS.GZUNGETC_DEPTH_P)
    with (rclientS := GzCallConcP.gzc_rclient) (str_out := fun _ _ => True)
         (GZERROR_STACK_S := GzWriteDS.GZERROR_DEPTH_P) (GZLOOK_DEPTH_S := GzRocDS.GZLOOK_DEPTH_P)
         (GZFETCH_DEPTH_S := GzRocDS.GZFETCH_DEPTH_P).
  all: first
    [ exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rpres_stk
    | exact GzCallConcP.gzc_rauxv_frame | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below
    | exact GzCallConcP.gzc_prelro_frame | exact GzCallConcP.gzc_rheap_hstore | exact GzCallConcP.gzc_rpres_x
    | exact GzCallConcP.gzc_rauxv_hstore | exact GzCallConcP.gzc_heap_apart_xsys | exact GzCallConcP.gzc_rpres_trans
    | exact GzCallConcP.gzc_rpres_weaken | exact GzCallConcP.gzc_rheap_disj | exact GzCallConcP.gzc_prelro_rpres
    | exact GzCallConcP.gzc_rpres_client | exact GzCallConcP.gzc_rpres_list | exact GzCallConcP.gzc_tls_client
    | exact GzCallConcP.gzc_rclient_above | exact GzCallConcP.gzc_bmap_keep | exact GzCallConcP.gzc_rauxv_tsys
    | exact GzCallConcP.gzc_rheap_tsys | exact GzCallConcP.gzc_sched_apart_tsys | exact GzCallConcP.gzc_sched_dstate
    | exact GzCallConcP.gzc_tsys_below
    | exact GzReadFrameP.gz_defrepC_heap_frame | exact GzReadFrameP.gz_infrepC_heap_frame
    | exact LibBlkMap.bmap_In | exact GzRpresLawsP.gz_tls_belowP | exact GzRpresLawsP.gz_rheap_tls_P
    | exact PSpPresNC.gz_rpres_nonclientP | exact PSpPresNC.gz_rclient_heapP
    | exact GzBmapLawsInstP.rheap_nodup_P | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzBmapLawsInstP.lbl_named_inst
    | exact GzGrantInst.gz_grant_unkeptP | exact GzMsgRoKitP.rheap_not_ro_P
    | exact (@GzLookInstP.look_inst_P rc)
    | exact (@GzReadClose2P.fetch_hyp_P rc (@GzLookInstP.look_inst_P_contract rc))
    | exact (@GzErrorSpecDP.gz_error_spec_s_stmtD_P rc strlen_spec_r2_proof.strlen_spec_r2 (@RF_mallocE.rmalloc_spec_e rc)
               SnprintfDynSL_proof.snprintf_dyn_proofSL (@RF_freeE.rfree_spec_e rc) (fun _ _ => True)
               GzWriteDS.GZERROR_DEPTH_P ltac:(apply Z.leb_le; vm_compute; reflexivity))
    | (intros; exact I)
    | (apply Z.leb_le; vm_compute; reflexivity)
    | lia ].
Qed.
