(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2Slow — the slow machine's one-call decode from the reference one, closed (pc-inflate,           ;       
      plain tops). NEW.

    ZL2/Z1fZ5Z1.dec_ref_slowH with its Section's trip facts plugged in exactly as ZL2/Z1fZ31.Z1A_finalz31 does
    (FMT_dispatch, PHz_dispatch, PHC_dispatchFl, I4bTrav.KEEP_dispatch_nz, ZLeaveUI.leave_ui). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateGarbBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateGarb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2f.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2d.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2i.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.Z5Call.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZS2Defs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.Z5Z1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.Z5Fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.Z5Close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZLeaveUI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bZ5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bTrav.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bFinS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bZ1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bFinS31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bZ31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.Z1fZ5Z1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z1fFmtDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fTravG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fTravP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fSess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fS2n31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fZ1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fFinS31.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem dec_slow_closed : forall WB, 0 < WB <= 15 -> forall (ptr : Type) (i : istate ptr) F x,
  HStartF WB i -> zdecH i F x -> zsdecH i F x.
Proof.
  intros WB HWB ptr i F x HS Dd.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (UB.ZL2.I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  exact (@UB.ZL2.Z1fZ5Z1.dec_ref_slowH _ ptr WB HWB UB.R2W.ZLeaveUI.leave_ui (FMT_dispatch Z_NO_FLUSH)
           (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K i F x HS Dd).
Qed.

End RtBudS.
