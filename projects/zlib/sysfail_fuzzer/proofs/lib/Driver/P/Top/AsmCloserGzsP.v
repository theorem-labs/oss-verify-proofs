(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS GzWriteDS GzCallConcP F_tramp_sys_read RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require gzgets_siteP strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_top GzFetchInstP GzLookInstP GzReadClose2P GzErrorSpecDP.
Open Scope Z_scope.

Lemma cl_gzs : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzgets_siteP.gzgets_siteP_stmt.
Proof.
  intros rc.
  exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gzgets_siteP_top.gzgets_siteP_proof_given rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZFETCH_DEPTH_P
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzFetchInstP.gz_fetch_instP rc
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLookInstP.look_inst_P_contract rc)
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzReadClose2P.dout_hyp_P rc)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sys_read.tramp_sys_read_spec)
    ltac:(split; apply Z.leb_le; vm_compute; reflexivity)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P
    (fun F LA =>
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzErrorSpecDP.gz_error_spec_s_stmtD_P rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e rc)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SnprintfDynSL_proof.snprintf_dyn_proofSL
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e rc)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_str_out F LA)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P
    ltac:(apply Z.leb_le; vm_compute; reflexivity))
    ltac:(split; apply Z.leb_le; vm_compute; reflexivity)).
Qed.
