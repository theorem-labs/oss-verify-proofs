(** * ZL2.Z2Slow — the slow machine's one-call decode from the reference one, closed (pc-inflate,           ;       
      plain tops). NEW.

    ZL2/Z1fZ5Z1.dec_ref_slowH with its Section's trip facts plugged in exactly as ZL2/Z1fZ31.Z1A_finalz31 does
    (FMT_dispatch, PHz_dispatch, PHC_dispatchFl, I4bTrav.KEEP_dispatch_nz, ZLeaveUI.leave_ui). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate HarnessFacts InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvApi
  InflateInvCall InflateInvW HarnessKit ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZTrack ZS2a ZS2Defs ZS2f ZS2iH ZS2d ZS2i ZS2m ZS2n Z5Call.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZSem ZS2e ZRun ZS2Defs3 ZS2Defs4 ZS2Defs5 Z5Dead Z5Dead2 Z5Leave ZRet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Z5Z1 Z5Fin Z5Close ZLeaveUI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import I4bRun I4bCore I4bZ5 I4bTrav I4bFinS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import I4bZ1A I4bS2l31 I4bFinS31 I4bZ31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Z1fZ5Z1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs Z1fTravG Z1fTravP Z1fSess Z1fS2n31 Z1fZ1A Z1fFinS31.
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
