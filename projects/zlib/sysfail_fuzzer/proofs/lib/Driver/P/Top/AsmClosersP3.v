(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ArmStmtS DPSImg RMalloc_iface RMallocTree RMallocRep SchedRepS GzRdOpsP
  GzRocDS GzWriteDS GzCallConcP GzReadFrameP GzBmapLawsInstP RF_mallocE RF_freeE GzRheapRoP GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP PSpPresNC GzGrantInst GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLookInstP GzReadClose2P GzReadClose3P GzErrorSpecDP GzFreadWRKP.
Open Scope Z_scope.

Lemma cl_gzfr : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzfread_stmtWRK rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzfread
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZFREAD_DEPTH_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
Proof.
  intros rc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzFreadWRKP.gzfread_WRK
    with (str_out := fun _ _ : Z => True) (GZREAD_DEPTH_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P)
         (GZERROR_DEPTH_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P).
  all: first
    [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres_refl
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_hstore
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_x | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_hstore
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_heap_apart_xsys | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_trans
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_weaken | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_disj
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_rpres | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_client
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_list | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_tls_client
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_above | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_mono
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap_keep
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap_In
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_tls_belowP | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_rheap_tls_P
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPresNC.gz_rpres_nonclientP | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPresNC.gz_rclient_heapP
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_P | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.bmap_lookup_inst
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.lbl_named_inst
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzGrantInst.gz_grant_unkeptP | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rheap_not_ro_P
    | exact (fun st LB m k x H Hk Hx => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRheapRoP.gzc_rheap_not_ro st LB m x H (ex_intro _ k (conj Hk Hx)))
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzReadClose3P.gz_read_PZ rc)
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadRunW2Pf.gz_read_runW2C
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzErrorSpecDP.gz_error_spec_s_stmtD_P rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
               (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e rc) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SnprintfDynSL_proof.snprintf_dyn_proofSL
               (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e rc) (fun _ _ : Z => True)
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P ltac:(apply Z.leb_le; vm_compute; reflexivity))
    | exact I
    | (repeat split; apply Z.leb_le; vm_compute; reflexivity)
    | lia ].
Qed.
