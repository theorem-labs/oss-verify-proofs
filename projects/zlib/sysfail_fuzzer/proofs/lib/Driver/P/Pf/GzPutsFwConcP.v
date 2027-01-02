(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WritePlain.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzWritePf GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS GzCallP GzCallConcP GzDpostSeqP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS GzRepsC GzPutStmtPS GzWriteSc GzWriteDS RHeapTailP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRclientSplitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_put_psC G_put_fwC GzCompInstP.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.

 
#[local] Ltac cbound := apply Z.leb_le; vm_compute; reflexivity.

Section GzPutsFwConcP.
  Context {rc : runConstT}.

   
  #[local] Ltac rd8 :=
    let s0 := fresh in let L0 := fresh in let m0 := fresh in let b0 := fresh in let x := fresh in
    let H1 := fresh in let H2 := fresh in let H3 := fresh in let bs := fresh in let B := fresh in let E := fresh in
    intros s0 L0 m0 b0 x H1 H2 H3;
    destruct (RHeapTailP.RHEAP_rd_upto8 s0 L0 m0 b0 x H1 H2 H3) as (bs & B & E & _);
    exists bs; split; [exact B | exact E].

   
  #[local] Ltac kit :=
    lazymatch goal with
    | |- context [GzOpenS.gz_error_spec_s_stmtD] => eapply GzCompInstP.inst_h_err; cbound
    | |- context [GzWriteSc.gz_write_stmtPc] => exact WritePlain.lower
    | |- context [GzWriteRun.gz_write_run_pb_stmt] => exact GzWritePf.gz_write_run_pb
    | |- context [GzWriteRun.gz_write_lfr_stmt] => exact GzWriteRunPf.gz_write_lfr
    | |- context [GzCallP.GZ_RHEAP_FRAME] => exact CC.gzc_rheap_frame
    | |- context [GzCallP.GZ_RHEAP_BELOW] => exact CC.gzc_rheap_below
    | |- context [GzCallP.GZ_RPRES_STK] => exact CC.gzc_rpres_stk
    | |- context [GzCallP.GZ_RAUXV_FRAME] => exact CC.gzc_rauxv_frame
    | |- context [GzCallP.GZ_SCHED_FRAME] => exact CC.gzc_sched_frame
    | |- context [GzCallP.GZ_SCHED_BELOW] => exact CC.gzc_sched_below
    | |- context [GzCallP.GZ_PRELRO_FRAME] => exact CC.gzc_prelro_frame
    | |- context [GzDpostSeqP.GZ_TLS_BELOW] => exact GzCompInstP.inst_tls_below
    | |- context [GzCallP.GZ_RHEAP_HSTORE] => exact CC.gzc_rheap_hstore
    | |- context [GzCallP.GZ_RPRES_X] => exact CC.gzc_rpres_x
    | |- context [GzCallP.GZ_RAUXV_HSTORE] => exact CC.gzc_rauxv_hstore
    | |- context [GzDpostSeqP.GZ_RPRES_TRANS] => exact CC.gzc_rpres_trans
    | |- context [GzDpostSeqP.GZ_RPRES_WEAKEN] => exact CC.gzc_rpres_weaken
    | |- context [GzDpostSeqP.GZ_RPRES_LIST] => exact CC.gzc_rpres_list
    | |- context [GzCallP.GZ_HEAP_APART_XSYS] => exact CC.gzc_heap_apart_xsys
    | |- context [GzCallP.GZ_RPRES_BLK] => exact CC.gzc_rpres_blk
    | |- context [GzCallP.GZ_RPRES_CLIENT] => exact CC.gzc_rpres_client
    | |- context [GzCallP.GZ_RCLIENT_ABOVE] => exact CC.gzc_rclient_above
    | |- context [GzCallP.GZ_RCLIENT_MONO] => exact CC.gzc_rclient_mono
    | |- context [GzCallP.GZ_RCLIENT_SPLIT] => exact GzRclientSplitP.gz_rclient_splitP
    | |- context [GzCallP.GZ_PRELRO_RPRES] => exact CC.gzc_prelro_rpres
    | |- context [GzCallP.GZ_TLS_CLIENT] => exact CC.gzc_tls_client
    | |- context [GzDpostSeqP.GZ_RHEAP_TLS] => exact GzCompInstP.inst_rheap_tls
    | |- context [GzBmapLawsP.GZ_BMAP_LOOKUP] => exact GzCompInstP.inst_bmap_lookup
    | |- context [GzBmapLawsP.GZ_RHEAP_NODUP] => exact GzCompInstP.inst_rheap_nodup
    | |- context [GzCallP.GZ_BMAP_KEEP] => exact CC.gzc_bmap_keep
    | |- context [GzCallP.BMAP_IN] => exact GzCompInstP.inst_bmap_in
    | |- context [GzStateP.GZ_DEFREP_HEAP_FRAME] => exact GzCompInstP.inst_fdh
    | |- context [GzStateP.GZ_INFREP_HEAP_FRAME] => exact GzCompInstP.inst_fih
    | |- 0 <= _ => cbound
    | |- forall _, _ => first [ exact PSpPres.rpres_refl | rd8 ]
    | |- _ => exact strlen_spec_r2_proof.strlen_spec_r2
    end.

   
  Theorem gzputs_stmtPS_concP : forall (F : ArmStmtS.actxS) (LA : list MallocBlocks.block),
    @GzPutStmtPS.gzputs_stmtPS rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp
      CC.gzc_rauxv_ok (CC.gzc_str_out F LA) CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient CC.gzc_bmap GRC.gz_defrepC
      GRC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P 0.
  Proof.
    intros F LA.
    eapply (@G_put_psC.gzputs_proof rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp
              CC.gzc_rauxv_ok (CC.gzc_str_out F LA) CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient CC.gzc_bmap GRC.gz_defrepC
              GRC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P 0).
    all: kit.
  Qed.

   
  Theorem gzfwrite_stmtPS_concP : forall (F : ArmStmtS.actxS) (LA : list MallocBlocks.block),
    @GzPutStmtPS.gzfwrite_stmtPS rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp
      CC.gzc_rauxv_ok (CC.gzc_str_out F LA) CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient CC.gzc_bmap GRC.gz_defrepC
      GRC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.
  Proof.
    intros F LA.
    eapply (@G_put_fwC.gzfwrite_proof rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp
              CC.gzc_rauxv_ok (CC.gzc_str_out F LA) CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient CC.gzc_bmap GRC.gz_defrepC
              GRC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P).
    all: kit.
  Qed.
End GzPutsFwConcP.
