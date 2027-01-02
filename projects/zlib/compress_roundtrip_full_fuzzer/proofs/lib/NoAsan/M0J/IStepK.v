(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate (d): IStep's copies are rzc_spec's own texts. ZL2.I4bRun.zstep at ivar_ref is
   IStepE.zstepL, and ZL2.RtMSpec.iask is IStepE.iaskL, by reflexivity. Builds over live k1r + rtw (ZL2). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I4bRun NoAsan.ZL2.RtMSpec.

Lemma zstep_eq : forall {ptr : Type} (i : IRealS.istate ptr) inb ao a fl,
  Core.ZL2.I4bRun.zstep ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref i inb ao a fl = zstepL i inb ao a fl.
Proof. reflexivity. Qed.

Lemma iask_eq : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) inb ao fl, NoAsan.ZL2.RtMSpec.iask i inb ao fl =
  iaskL i inb ao fl.
Proof. reflexivity. Qed.
