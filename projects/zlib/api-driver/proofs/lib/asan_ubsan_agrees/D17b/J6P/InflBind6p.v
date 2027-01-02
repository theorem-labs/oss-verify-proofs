(*         (close-out census rows B2 / B4,           ;          ): the P twins of J6U/ICall6's LOOP6 and J6U/ICall6h's
   HLOOP6, which the P call layer (ICall6p, ZiInflCompHP.zi_inflate_p) takes as named premises:
   - [cb_c_p]: InflA_Cl3p's cb_c_stmt from spec/zmodel's InfcArms5.CB, whose ALeave case has one more conjunct (WCL);
   - [LOOP6p] / [HLOOP6p]: InflArms6p.loop6p / InflHdArms6p.hloop6 over the laid plain machine theorems (memcpy, adler32,
     inflate_table, inflate_fast,        's crc32 bridges J6P/Callee6cBp) and the laid model rows (      's census
             ffokc, fastok, cl_pinvc, ll1_stepc, ll2c, dispatch_okc, here in their P copies). NEW. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_Cl3p InflArms6p InflHdArms6p InflCtx6p InflHdLoopp Callee6cBp ITok6p
  Itab6p IfFast6p InffastOkp CalleeAdlerAny6p InfcClPinvP InfcLlP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop InfcFastOk InfcArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.
Local Open Scope Z_scope.

(** cb_c_stmt on P: InfcArms5.CB with the ALeave case's WCL conjunct dropped *)
Lemma cb_c_p : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.
Proof.
  intros NI NO WN TOT0 HNI HNO w PI Hm Hhv.
  pose proof (InfcArms5.CB NI NO WN TOT0) as H.
  repeat match type of H with
  | 0 <= NI < 2 ^ 32 -> _ => specialize (H HNI)
  | 0 <= NO < 2 ^ 32 -> _ => specialize (H HNO)
  end.
  specialize (H w PI Hm Hhv). revert H.
  lazymatch goal with |- (match ?e with _ => _ end) -> _ => destruct e end; tauto.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the hp = 0 loop on P *)
Definition LOOP6p : InflCtx6p.loop_stmt :=
  @InflArms6p.loop6p fx CalleeKits6p.memcpy_run6p_ok CalleeKits6p.ROM6p ITok6p.ROM6_of_rod6p
    CalleeAdlerAny6p.adler32_any_run6p_ok
    (Callee6cBp.crc32_run6pj_rl CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
    (Callee6cBp.crc32_null_run6pj_ok CalleeKits6p.ROM6p)
    Itab6p.itable_run6p_ok IfFast6p.inflate_fast_spec6p_holds
    InfcFfOk.ffokc InfcFastOk.fastok InffastOkp.GFOB InffastOkp.FFRAME
    InfcClPinvP.cl_pinvc cb_c_p InfcLlP.ll1_stepc InfcLlP.ll2c InfcLoop.dispatch_okc.

(** the header loop on P *)
Definition HLOOP6p : InflHdLoopp.hloop_stmt :=
  @InflHdArms6p.hloop6 fx CalleeKits6p.memcpy_run6p_ok CalleeKits6p.ROM6p ITok6p.ROM6_of_rod6p
    CalleeAdlerAny6p.adler32_any_run6p_ok
    (Callee6cBp.crc32_run6pj_rl CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
    (Callee6cBp.crc32_null_run6pj_ok CalleeKits6p.ROM6p)
    Itab6p.itable_run6p_ok IfFast6p.inflate_fast_spec6p_holds
    InfcFfOk.ffokc InfcFastOk.fastok InffastOkp.GFOB InffastOkp.FFRAME
    InfcClPinvP.cl_pinvc cb_c_p InfcLlP.ll1_stepc InfcLlP.ll2c InfcLoop.dispatch_okc.

End FXG.
