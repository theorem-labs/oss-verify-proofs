(*         (C3p, ZC_P's DINF row,           ;          ): DINF for uncompress2's stream on the plain build, at hp = 0
   (ZiStmtHk0P.inflate_stmtP_h0 at ZiStmtHkP.HI_ZC: zlib's zcalloc / zcfree, no block header), the zc instance of the
   hook-generic lift ZiInflHkP.infl_stmt_h0. The P twin of       's                , by hand:
   - the call layer's statements: the laid ones ZiInflCloseP passes for the fa stream (InflBind6p's loop, Callee6cBp's
     crc32,       's model rows);
   - the hooks: ZcHookZaP's laid zcalloc steps through HookGP's zc bridges; HookGP.hk_ok_zc for the instance's facts;
   - LXS4 off SYNC: CAR v4's car_lxs;
   - PRIME_UNDERFLOW (SHORT's P half, the twin of       's       ): InflPadAt.pad_at, any 4 bytes below inp with
     pad_ok; the call theorems take the pad and pc-inflate's pad_obliv_ok (PAD_OBLIV) gives the model's run.
   [dinf0_zcP_of] names malloc's contract, as U's dinf0_zc does; [dinf0_zcP] discharges it with P's proved
   RF_malloc_spec.rmalloc_spec (ZiInflCloseP's), so it has no premise. NEW. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState InfcLoop InfcCall InflatePad InfcWb0 InflateCarrier.
Import -(notations) InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_iface RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookZaP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiStmtHkP ZiStmtHk0P HookGP ZiInflHkP.

Section ZiInflZcP.
  Context {rc : runConstT}.

  Theorem dinf0_zcP_of :
    RMalloc_iface.rmalloc_stmt ->
    ZiStmtHk0P.inflate_stmtP_h0 ZiStmtHkP.HI_ZC.
  Proof.
    intros MALLOC.
    exact (ZiInflHkP.infl_stmt_h0 (hi := ZiStmtHkP.HI_ZC)
             (fun fx => @InflBind6p.LOOP6p fx) (fun fx => @Callee6cBp.crc32_run6pj_rl fx CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
             InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
             (HookGP.zalloc_hook_granted_g_zc (ZcHookZaP.zc_zalloc_granted_ok MALLOC))
             (HookGP.zalloc_hook_denied_g_zc ZcHookZaP.zc_zalloc_denied_ok)
             (fun s C => InflateCarrier.car_lxs s C)).
  Qed.

  (** malloc's contract on P is proved (RF_malloc_spec, as ZiInflCloseP passes it) *)
  Theorem dinf0_zcP : ZiStmtHk0P.inflate_stmtP_h0 ZiStmtHkP.HI_ZC.
  Proof. exact (dinf0_zcP_of RF_malloc_spec.rmalloc_spec). Qed.
End ZiInflZcP.
