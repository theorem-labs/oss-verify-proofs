(*         (Part D,           ): ZI_P's reset field on the concrete srep_inf (ZiRepP), on the set-16 PLAIN build, the
   twin of pc-inflate's                 
                    , zlib 1.4: inflateReset is HOOKED (it frees the window when wbits differs from the requested
   reqbits, then stores wbits := reqbits and wrap := reqwrap, then resets), so the 1.3.1 pure statement
   (ZiStmtDP.inflateReset_stmtP over InflateApi2.inflateReset_m) is gone and with it this text's hand walk, which was
   inflateResetKeep's with the window counters' two stores. The 1.4 statement is ZiStmt2DP.inflateReset_stmtP (over
   InflateSync.inflateResetH_m, premises CARq and CARw); its proof is ZiReset2PProof.zi_resetH, beside inflateReset2's:
   the same machine layer (H_reset2P / H_ir2RunP) and the same two posts at wr := reqwrap, w := reqbits.
   [reset_P] keeps its name for its citers; it now takes free's contract (the zfree hook), as zi_reset2P_ok does. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiReset2PProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP.                              

Section ResetP.
  Context {rc : runConstT}.

  Theorem reset_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_iface.rfree_stmt -> ZiStmt2DP.inflateReset_stmtP ZiRepP.srep_inf.
  Proof. intros FREE. exact (ZiReset2PProof.zi_resetH_ok FREE). Qed.
End ResetP.
