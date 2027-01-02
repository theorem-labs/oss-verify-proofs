(*        (Part D, C3,           ;           /       ,                    ): DINF for uncompress2's stream, at hp = 0
   (ZiStmtHk0U.inflate_stmtU_h0 at ZiStmtHkU.HI_ZC: zlib's zcalloc / zcfree, no block header), the zc instance of the
   hook-generic lift ZiInflHkU.infl_stmt_h0.
   - J6U's model rows: the laid theorems ZiLib2U names for the fa stream (the same statements).
   - The hooks: ZcHookU's laid zcalloc steps through HookGU's zc bridges; HookGU.hk_ok_zc for the instance's facts.
   - LXS4 off SYNC: CAR v4's car_lxs.
   - PRIME_UNDERFLOW (      ): InflPadAt.pad_at, any 4 bytes below inp with pad_ok; the call theorems take the pad and
     pc-inflate's pad_obliv_ok (PAD_OBLIV) gives the model's run.
   Still named: malloc's contract (the top's). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateState InflateArms InflateInv InflateInvC InfcLoop InfcCall
  InflatePad InfcWb0 InfcFastOk InfcArms5 InflateIeq InflateCarrier.
Import -(notations) InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InfcClPinvU InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiStmtHkU ZiStmtHk0U HookGU ZiInflHkU ZiLib2U.

Section ZiInflZcU.
  Context {rc : runConstT}.

  Theorem dinf0_zc :
    RMalloc_iface.rmalloc_stmt ->
    ZiStmtHk0U.inflate_stmtU_h0 ZiStmtHkU.HI_ZC.
  Proof.
    intros MALLOC.
    exact (ZiInflHkU.infl_stmt_h0 (hi := ZiStmtHkU.HI_ZC)
             InfcFfOk.ffokc InfcFastOk.fastok InfcClPinvU.cl_pinvc ZiLib2U.cb_c_ok InfcLlU.ll1_stepc InfcLlU.ll2c
             InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
             (HookGU.zalloc_hook_granted_g_zc (ZcHookU.zc_zalloc_granted_ok MALLOC))
             (HookGU.zalloc_hook_denied_g_zc ZcHookU.zc_zalloc_denied_ok)
             (fun s C => InflateCarrier.car_lxs s C)).
  Qed.
End ZiInflZcU.
