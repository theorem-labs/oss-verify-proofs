From Stdlib Require Import ZArith List PeanoNat.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import Z12WalkDefs ZERO12VVerdictDefs ZERO12VZeroedDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZF3Data.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZL3Data.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyVerdict.
Import ListNotations. Local Open Scope Z_scope.
Lemma checked_entry : v_entry XS_E [(ZF3Data.ZP30, ZK_0, ZF3Data.ZG30); (ZF3Data.ZP31, ZK_1, ZF3Data.ZG31); (ZF3Data.ZP32, ZK_2, ZF3Data.ZG32)] ZL3Data.ZL3
  (later_startA z12_zw_lo z12_zw_hi (z12_zero_conds 3)).
Proof.
  lazy_goal.
  split.
  - intros image fx. vm_cast_no_check (eq_refl true).
  - split.
    + vm_cast_no_check (eq_refl true).
    + apply Nat.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions checked_entry.
