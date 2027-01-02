From Stdlib Require Import List ZArith PeanoNat.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import Z12WalkDefs ZERO12VVerdictDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require HT0Data HT1Data HT2Data.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require TailLaterData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyVerdict.
Import ListNotations. Local Open Scope Z_scope.
Lemma checked_entry : v_entry XS_E [(HT0Data.CK_P, TAIL_K0, HT0Data.CK_G); (HT1Data.CK_P, TAIL_K1, HT1Data.CK_G); (HT2Data.CK_P, TAIL_K2, HT2Data.CK_G)] TailLaterData.Z12PTH_later (later_startA z12_tail_lo z12_tail_hi z12_pos_cs).
Proof.
  lazy_goal.
  split.
  - intros image fx. vm_cast_no_check (eq_refl true).
  - split.
    + vm_cast_no_check (eq_refl true).
    + apply Nat.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions checked_entry.
