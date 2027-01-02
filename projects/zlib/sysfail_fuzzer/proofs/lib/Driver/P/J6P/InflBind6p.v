(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflA_Cl3p InflArms6p InflHdArms6p InflCtx6p InflHdLoopp Callee6cBp ITok6p Itab6p IfFast6p InffastOkp CalleeAdlerAny6p InfcClPinvP InfcLlP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcFastOk InfcArms5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
Local Open Scope Z_scope.

 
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition LOOP6p : InflCtx6p.loop_stmt :=
  @InflArms6p.loop6p fx CalleeKits6p.memcpy_run6p_ok CalleeKits6p.ROM6p ITok6p.ROM6_of_rod6p
    CalleeAdlerAny6p.adler32_any_run6p_ok
    (Callee6cBp.crc32_run6pj_rl CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
    (Callee6cBp.crc32_null_run6pj_ok CalleeKits6p.ROM6p)
    Itab6p.itable_run6p_ok IfFast6p.inflate_fast_spec6p_holds
    InfcFfOk.ffokc InfcFastOk.fastok InffastOkp.GFOB InffastOkp.FFRAME
    InfcClPinvP.cl_pinvc cb_c_p InfcLlP.ll1_stepc InfcLlP.ll2c InfcLoop.dispatch_okc.

 
Definition HLOOP6p : InflHdLoopp.hloop_stmt :=
  @InflHdArms6p.hloop6 fx CalleeKits6p.memcpy_run6p_ok CalleeKits6p.ROM6p ITok6p.ROM6_of_rod6p
    CalleeAdlerAny6p.adler32_any_run6p_ok
    (Callee6cBp.crc32_run6pj_rl CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
    (Callee6cBp.crc32_null_run6pj_ok CalleeKits6p.ROM6p)
    Itab6p.itable_run6p_ok IfFast6p.inflate_fast_spec6p_holds
    InfcFfOk.ffokc InfcFastOk.fastok InffastOkp.GFOB InffastOkp.FFRAME
    InfcClPinvP.cl_pinvc cb_c_p InfcLlP.ll1_stepc InfcLlP.ll2c InfcLoop.dispatch_okc.

End FXG.
