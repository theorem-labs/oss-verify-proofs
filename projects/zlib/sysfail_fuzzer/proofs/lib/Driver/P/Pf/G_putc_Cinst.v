(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WritePlain.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuFuel GzWritePf GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzPutStmtPS GzWriteDS GzRpresFreshP GzZrPremF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFpKeepSP GzFpResultInstP GzBmapLawsInstP GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_C G_zero_inst GzCompAtPBind GzCompInstP.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.

Section GzPutcCInst.
  Context {rc : runConstT}.

  Theorem gzputc_closerP :
    @GzPutStmtPS.gzputc_stmtPS rc
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
      GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.
  Proof.
    exact (@G_putc_C.gzputc_proof rc
      CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok (fun _ _ => True)
      CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P
        (GzCompInstP.inst_h_err (fun _ _ => True) GzWriteDS.GZERROR_DEPTH_P
                     ltac:(apply Z.leb_le; vm_compute; reflexivity))
        WritePlain.lower
        ltac:(eapply G_zero_inst.gz_zero_at_conc; eapply GzZrPremF.gz_zero_at_c2;
                     [ exact GzCompAtPBind.zcomp_at5_P | exact GzCompAtPBind.zinit_at5_P_closed
                     | repeat split; apply Z.leb_le; vm_compute; reflexivity ])
        DeflMuFuel.dloop_fuel
        GzWritePf.gz_write_run_pb
        GzWriteRunPf.gz_write_lfr
        ltac:(apply Z.leb_le; vm_compute; reflexivity)
        CC.gzc_rheap_frame CC.gzc_rheap_below CC.gzc_rpres_stk CC.gzc_rauxv_frame
        CC.gzc_sched_frame CC.gzc_sched_below CC.gzc_prelro_frame
        GzCompInstP.inst_tls_below
        CC.gzc_rheap_hstore CC.gzc_rpres_x CC.gzc_rauxv_hstore
        CC.gzc_rpres_trans CC.gzc_rpres_weaken CC.gzc_rpres_list
        CC.gzc_heap_apart_xsys CC.gzc_rpres_blk CC.gzc_rpres_client
        CC.gzc_rclient_above CC.gzc_rheap_disj CC.gzc_prelro_rpres CC.gzc_tls_client
        GzCompInstP.inst_rheap_tls
        GzBmapLawsInstP.bmap_lookup_inst GzBmapLawsInstP.rheap_nodup_P
        CC.gzc_bmap_keep
        GzCompInstP.inst_bmap_in
        PSpPres.rpres_refl
        GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame
        GzRpresFreshP.gz_rpres_restrictP GzRpresFreshP.gz_rclient_freshP
        (GzFpKeepSP.gz_fp_keep_S_of CC.gzc_RHEAP GzFpResultInstP.gz_fp_keepP)).
  Qed.
End GzPutcCInst.
