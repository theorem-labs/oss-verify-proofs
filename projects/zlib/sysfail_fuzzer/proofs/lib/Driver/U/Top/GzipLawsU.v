(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzWriteDSU
  GzRpresFreshU GzCstoreU GzRheapApartU GzRheapWordU GzReadFrameHU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU GzMsgRoKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSspLawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU238.
Open Scope Z_scope.

Ltac gzip_law := first [
  exact ClosedArmsU238.comp_U | exact ClosedArmsU238.zero_U
  | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzBmapLawsInstP.rheap_nodup_U
  | exact GzCallConcU.gzc_bmap_keepU | exact GzCallConcU.gzc_heap_apart_xsysU
  | exact GzCallConcU.gzc_prelro_frameU | exact GzCallConcU.gzc_prelro_hstoreU
  | exact GzCallConcU.gzc_prelro_rpresU | exact GzCallConcU.gzc_rauxv_frameU
  | exact GzCallConcU.gzc_rauxv_hstoreU | exact GzCallConcU.gzc_rclient_aboveU
  | exact GzCallConcU.gzc_rclient_monoU | exact GzCallConcU.gzc_rheap_belowU
  | exact GzCallConcU.gzc_rheap_disjU | exact GzCallConcU.gzc_rheap_frameU
  | exact GzCallConcU.gzc_rheap_hstoreU | exact GzCallConcU.gzc_rheap_posU
  | exact GzCallConcU.gzc_rpres_blkU | exact GzCallConcU.gzc_rpres_clientU
  | exact GzCallConcU.gzc_rpres_listU | exact GzCallConcU.gzc_rpres_stkU
  | exact GzCallConcU.gzc_rpres_transU | exact GzCallConcU.gzc_rpres_weakenU
  | exact GzCallConcU.gzc_rpres_xU | exact GzCallConcU.gzc_sched_belowU
  | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_tls_clientU
  | exact GzCstoreU.gz_rclient_blkU | exact GzFpResultU.gz_fp_keepU
  | exact GzMsgRoKitU.rheap_not_ro_U | exact GzReadFrameHU.gz_defrepC_heap_frame
  | exact GzReadFrameHU.gz_infrepC_heap_frame | exact GzReadFrameHU.gz_rhinvC_frame
  | exact GzRheapApartU.gz_rheap_imgU | exact GzRheapWordU.gz_rheap_wordU
  | exact GzRheapWordU.gz_static_wordU | exact GzRpresFreshU.gz_rclient_freshU
  | exact GzRpresFreshU.gz_rpres_restrictU | exact GzRpresLawsU.gz_rheap_tls_U
  | exact GzRpresLawsU.gz_rpres_shiftU | exact GzRpresLawsU.gz_tls_belowU
  | exact GzSspLawU.gzc_rheap_sspU | exact LibBlkMap.bmap_In ].
