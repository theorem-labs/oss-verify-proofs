(*                    PROOF of the R3 site inflateSync_site_r2 (                                    md5            ,          ),
   at the concrete representation:                                (    's word       ,     item 2). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflateSync_site_r2_proof (   ).
   inflateSync_site_r2_proof : forall {rc} srep_def srep_inf trep tfp, (the 11-15 Section laws of P_syncO.v l.96-106:
   srep_def_frame, srep_inf_frame, srep_def_map, srep_inf_map, trep_frame, trep_fp) -> SREP_INF_CUR -> SREP_INF_TIN_P (the 11-15
   interims l.117, l.123) -> ZiStmt2DP.inflateSync_stmtP srep_inf (the zlib contract, a premise by     b) ->
   inflateSync_site_r2_stmt (librepP srep_def srep_inf trep tfp) hpP.
   Route: D17b/DP/Tr2/Sp/P_isync_site.v (      ), from w2 D17b/DP/Sp/P_syncO.v l.433-757 without the inflateSyncPoint step. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_isync_site.

Definition inflateSync_site_r2_proof := @P_isync_site.inflateSync_site_proofP.
