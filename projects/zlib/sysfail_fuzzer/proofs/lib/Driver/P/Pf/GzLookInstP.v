(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzCallConcP GzCallInstS GzReadPW2C GzRocDS GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadFrameP GzBmapLawsInstP GzCstoreP GzWriteDS RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface GzFpResultInstP GzRheapRoP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP GZ_STR_OUT_RO_lawS ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP GzIinit2PC GzIresetNP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP GzMallocCalleeP GzFreeCalleeP GzMemcpyCalleeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRheapWrP GzLookAllocP GzAvailInstP GzLookPfP.

#[local] Open Scope Z_scope.

Section GzLookInstP.
  Context {rc : runConstT}.

   
  Local Ltac gzerr :=
    exact (@GzErrorSpecDP.gz_error_spec_s_stmtD_P rc strlen_spec_r2_proof.strlen_spec_r2 (@RF_mallocE.rmalloc_spec_e rc)
             SnprintfDynSL_proof.snprintf_dyn_proofSL (@RF_freeE.rfree_spec_e rc) (fun _ _ => True)
             GzWriteDS.GZERROR_DEPTH_P ltac:(apply Z.leb_le; vm_compute; reflexivity)).
   
  Local Ltac callee :=
    first
      [ exact (@GzMallocCalleeP.malloc_spec_zSP rc)
      | exact (@GzFreeCalleeP.free_spec_zSP rc)
      | exact (@GzIinit2PC.iinit2_gz_spec_zSP_closed rc ZiStmtDP.ZI_STACK_P (Z.le_refl _))
      | exact (@GzIresetNP.ireset_gz_spec_zSP_N rc ZiStmtDP.ZI_STACK_P ltac:(lia))
      | exact (GzIresetNP.ireset_gz_spec_zSP_N ZiStmtDP.ZI_STACK_P ltac:(lia))
      | exact (@GzMemcpyCalleeP.memcpy_gz_spec_SP_NB rc 0)
      | exact (GzMemcpyCalleeP.memcpy_gz_spec_SP_NB 0)
      | exact (@GzAvailInstP.gz_avail_instP rc)
      | gzerr ].
   
  Local Ltac depth :=
    first [ split; apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity ].
   
  Local Ltac infrep_wr :=
    let m := fresh "m" in let L := fresh "L" in let pv := fresh "pv" in let z := fresh "z" in let s := fresh "s" in
    let HA := fresh "HA" in let H := fresh "H" in
    intros m L pv z s H; unfold GzRepsC.gz_infrepC in H; destruct H as [HA H];
    exact (ZiRepP.srep_inf_h_wr _ _ _ _ _ _ _ H).
   
  Local Ltac str_out_ro := unfold GZ_STR_OUT_RO_lawS.GZ_STR_OUT_RO; intros; exact I.

  Theorem look_inst_P :
    @GzReadPW2C.gz_look_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_look GzRocDS.GZLOOK_DEPTH_P.
  Proof using.
    eapply (@GzLookPfP.gz_look_walkP rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
              GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
              GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
              GzRepsC.gz_infrepC).
     
    all: first [ callee | idtac ].
    all: first
      [ exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rauxv_frame
      | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below | exact GzCallConcP.gzc_prelro_frame
      | exact GzCallInstS.gz_prelro_frameS_arm
      | exact GzRpresLawsP.gz_tls_belowP | exact GzCallConcP.gzc_rheap_hstore | exact GzCallConcP.gzc_rpres_x
      | exact GzCallConcP.gzc_rauxv_hstore | exact GzCallConcP.gzc_heap_apart_xsys
      | exact GzCallConcP.gzc_rpres_trans | exact GzCallConcP.gzc_rpres_weaken
      | exact GzRpresLawsP.gz_rpres_trans_P | exact GzRpresLawsP.gz_rpres_weaken_P | exact GzRpresLawsP.gz_rpres_shiftP
      | exact GzCallConcP.gzc_rpres_client | exact GzRpresLawsP.gz_rpres_clientP
      | exact GzCallConcP.gzc_rclient_above | exact GzRpresLawsP.gz_rclient_aboveP | exact GzCallConcP.gzc_rclient_mono
      | exact GzReadFrameP.gz_defrepC_heap_frame | exact GzReadFrameP.gz_infrepC_heap_frame
      | exact GzCallConcP.gzc_rpres_stk | exact LibBlkMap.bmap_In
      | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzBmapLawsInstP.rheap_nodup_P | exact GzCallConcP.gzc_bmap_keep
      | exact GzCallConcP.gzc_prelro_rpres | exact GzRpresLawsP.gz_prelro_rpresP
      | exact GzCallConcP.gzc_tls_client | exact GzRpresLawsP.gz_tls_clientP
      | exact GzCallConcP.gzc_rpres_list | exact GzRpresLawsP.gz_rheap_tls_P | exact GzCallConcP.gzc_rheap_disj
      | exact GzCstoreP.gz_rclient_blkP | exact GzCallConcP.gzc_rheap_pos
      | infrep_wr
      | exact GzRpresFreshP.gz_rpres_restrictP | exact (@GzRpresFreshP.gz_rpres_restrictP rc)
      | exact GzRpresFreshP.gz_rclient_freshP | exact (@GzRpresFreshP.gz_rclient_freshP rc)
      | exact GzBmapHead.gz_bmap_head_bmap
      | str_out_ro
      | exact GzRheapRoP.gzc_rheap_not_ro | exact (@GzRheapRoP.gzc_rheap_not_ro rc)
      | exact GzLookAllocP.gz_rheap_align8_P | exact (@GzLookAllocP.gz_rheap_align8_P rc)
      | exact GzFpResultInstP.bmap_inj
      | exact GzBmapLawsInstP.lbl_named_inst
      | exact GzRheapWrP.gz_rheap_wrP | exact (@GzRheapWrP.gz_rheap_wrP rc)
      | depth ].
  Qed.
End GzLookInstP.
