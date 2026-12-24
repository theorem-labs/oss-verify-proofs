From Stdlib Require Import PeanoNat.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import Z12WalkDefs ZERO12VVerdictDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require Import ShortBodyData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require Import SmallFirstData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyVerdict.
Lemma short_body_head : Z12SQ_P = SmallFirstData.SM_Q /\ Z12SQ_K = SM_KQ /\ Z12SQ_G = SmallFirstData.SM_GQ.
Proof. repeat split; reflexivity. Qed.
Lemma checked_body : v_short_body XS_B ShortBodyData.SM_BODY SmallFirstData.SM_Q SM_KQ SmallFirstData.SM_GQ.
Proof.
  lazy_goal.
  split.
  - intros image fx. vm_cast_no_check (eq_refl true).
  - split.
    + vm_cast_no_check (eq_refl true).
    + apply Nat.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions checked_body.
