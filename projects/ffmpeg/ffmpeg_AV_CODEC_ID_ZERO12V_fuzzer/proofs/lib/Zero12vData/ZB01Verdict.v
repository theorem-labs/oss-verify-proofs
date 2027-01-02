From Stdlib Require Import PeanoNat.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import Z12WalkDefs ZERO12VVerdictDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require Import ZB01Data.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyVerdict.
Lemma body_head_bound : ZBodyK = ZK_1.
Proof. reflexivity. Qed.
Lemma checked_body : v_held XS_B CZeroedInlineBody ZBodyP ZK_1 ZBodyG.
Proof.
  lazy_goal.
  split.
  - intros image fx. vm_cast_no_check (eq_refl true).
  - split.
    + vm_cast_no_check (eq_refl true).
    + apply Nat.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions checked_body.
