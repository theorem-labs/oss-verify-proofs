(*         (close-out census row B4,           ;          ): ZiStmt2DP.inflate_stmtP on the concrete srep_infP / ZtHrepP,
   the binder ZI_INFLATE of P_infpush.infpush_P (arm 20 P), from        's ZiInflCompHP.zi_inflate_p (           G at
   hp <> 0 discharged) over J6P/InflBind6p's loops, J6P/Callee6cBp's crc32,       's laid model rows (spec/zmodel
   InfcLoop / InfcCall / InflatePad / InfcWb0) and HookRawPProof's two hooks (malloc's contract discharged).
   r2 (row B1): no Section hypothesis is left; win0_stmt (false as stated) is gone with       's win0 window, the call
   theorems take CAR's WCL. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop InfcCall InflatePad InfcWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_malloc_spec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInflCompHP HookRawPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP.                              

Section CloseP.
Context {rc : runConstT}.

Theorem inflate_stmtP_ok : @ZiStmt2DP.inflate_stmtP rc ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp.
Proof.
  exact (ZiInflCompHP.zi_inflate_p (fun fx => @InflBind6p.LOOP6p fx) (fun fx => @InflBind6p.HLOOP6p fx)
           (fun fx => @Callee6cBp.crc32_run6pj_rl fx CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
           InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc InfcCall.postc
           InfcWb0.askwb (HookRawPProof.zalloc_hook_granted_ok RF_malloc_spec.rmalloc_spec)
           HookRawPProof.zalloc_hook_denied_ok).
Qed.
End CloseP.
