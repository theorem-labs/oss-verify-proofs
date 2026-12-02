(* unit-d           , M0 inflate (d): IStep's copies are rzc_spec's own texts. ZL2.I4bRun.zstep at ivar_ref is
   IStepE.zstepL, and ZL2.RtMSpec.iask is IStepE.iaskL, by reflexivity. Builds over live k1r + rtw (ZL2). *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
(* kitfix4 alias stage: Module I4R := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun expanded *)
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)

Lemma zstep_eq : forall {ptr : Type} (i : GR.istate ptr) inb ao a fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun.zstep SS.ivar_ref i inb ao a fl = zstepL i inb ao a fl.
Proof. reflexivity. Qed.

Lemma iask_eq : forall (i : GR.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) inb ao fl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask i inb ao fl = iaskL i inb ao fl.
Proof. reflexivity. Qed.
