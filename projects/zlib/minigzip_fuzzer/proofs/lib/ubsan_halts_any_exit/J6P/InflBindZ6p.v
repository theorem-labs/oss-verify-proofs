(*         2026-11-02 (HNE-2 plain P5 prep, gzio): the head-NULL half of        's J6P/InflBind6p. gzio's inflate runs
   with state->head = NULL (D4's is_head = 0), so the P call layer (ICall6p / ICall6Bp / ICallN6p) needs LOOP6p only, not
   the header loop HLOOP6p (and its InflHdArms6p / InflHdLoopp cone). The text of cb_c_p and LOOP6p is InflBind6p's.
   NEW. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflA_Cl3p InflArms6p InflCtx6p Callee6cBp ITok6p
  Itab6p IfFast6p InffastOkp CalleeAdlerAny6p InfcClPinvP InfcLlP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InfcLoop InfcFastOk InfcArms5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require CalleeKits6p.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the hp = 0 loop on P *)
Definition LOOP6p : InflCtx6p.loop_stmt :=
  @InflArms6p.loop6p fx CalleeKits6p.memcpy_run6p_ok CalleeKits6p.ROM6p ITok6p.ROM6_of_rod6p
    CalleeAdlerAny6p.adler32_any_run6p_ok
    (Callee6cBp.crc32_run6pj_rl CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
    (Callee6cBp.crc32_null_run6pj_ok CalleeKits6p.ROM6p)
    Itab6p.itable_run6p_ok IfFast6p.inflate_fast_spec6p_holds
    InfcFfOk.ffokc InfcFastOk.fastok InffastOkp.GFOB InffastOkp.FFRAME
    InfcClPinvP.cl_pinvc cb_c_p InfcLlP.ll1_stepc InfcLlP.ll2c InfcLoop.dispatch_okc.

End FXG.
