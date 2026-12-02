(* unit-d           , M0 inflate (d): IStep's copies are rzc_spec's own texts. ZL2.I4bRun.zstep at ivar_ref is
   IStepE.zstepL, and ZL2.RtMSpec.iask is IStepE.iaskL, by reflexivity. Builds over live k1r + rtw (ZL2). *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I4bRun OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module I4R := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I4bRun.
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.

Lemma zstep_eq : forall {ptr : Type} (i : GR.istate ptr) inb ao a fl,
  I4R.zstep SS.ivar_ref i inb ao a fl = zstepL i inb ao a fl.
Proof. reflexivity. Qed.

Lemma iask_eq : forall (i : GR.istate RMS.gptr) inb ao fl, RMS.iask i inb ao fl = iaskL i inb ao fl.
Proof. reflexivity. Qed.
