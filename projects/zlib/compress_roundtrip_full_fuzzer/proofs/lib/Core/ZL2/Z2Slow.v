(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Slow — the slow machine's one-call decode from the reference one, closed (pc-inflate,           ;       
      plain tops). NEW.

    ZL2/Z1fZ5Z1.dec_ref_slowH with its Section's trip facts plugged in exactly as ZL2/Z1fZ31.Z1A_finalz31 does
    (FMT_dispatch, PHz_dispatch, PHC_dispatchFl, I4bTrav.KEEP_dispatch_nz, ZLeaveUI.leave_ui). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts ubsan_halts.ZlibSpec.zmodel.InflateGarbBase
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.InflateInvW ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZTrack Core.R2W.ZS2a
  Core.R2W.ZS2Defs Core.R2W.ZS2f Core.R2W.ZS2iH Core.R2W.ZS2d Core.R2W.ZS2i Core.R2W.ZS2m Core.R2W.ZS2n
  Core.R2W.Z5Call.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.ZS2e Core.R2.ZRun
  Core.R2.ZS2Defs3 Core.R2.ZS2Defs4 Core.R2.ZS2Defs5 Core.R2.Z5Dead Core.R2.Z5Dead2 Core.R2.Z5Leave Core.R2.ZRet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.Z5Z1 Core.R2W.Z5Fin Core.R2W.Z5Close
  Core.R2W.ZLeaveUI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I4bRun Core.ZL2.I4bCore
  Core.ZL2.I4bZ5 Core.ZL2.I4bTrav Core.ZL2.I4bFinS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I4bZ1A Core.ZL2.I4bS2l31
  Core.ZL2.I4bFinS31 Core.ZL2.I4bZ31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.Z1fZ5Z1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z1fFmtDefs Core.ZL2.Z1fTravG
  Core.ZL2.Z1fTravP Core.ZL2.Z1fSess Core.ZL2.Z1fS2n31 Core.ZL2.Z1fZ1A Core.ZL2.Z1fFinS31.
Import ListNotations.
Local Open Scope Z_scope.

Theorem dec_slow_closed : forall WB, 0 < WB <= 15 -> forall (ptr : Type) (i : istate ptr) F x,
  HStartF WB i -> zdecH i F x -> zsdecH i F x.
Proof.
  intros WB HWB ptr i F x HS Dd.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  exact (@Z1fZ5Z1.dec_ref_slowH ptr WB HWB ZLeaveUI.leave_ui (FMT_dispatch Z_NO_FLUSH)
           (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K i F x HS Dd).
Qed.
