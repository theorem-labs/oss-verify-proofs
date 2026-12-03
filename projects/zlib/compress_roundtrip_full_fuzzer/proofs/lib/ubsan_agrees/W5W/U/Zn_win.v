(* W5W (                  , the UBSan bridge): W5N/P/Zn_win.v md5                                 , image-free, renamed to the U trees (                ). *)
(* W5N (                  , N4: inflate at every window 8..15): NEW. The two arithmetic facts about the window size
   1 << wbits that the window-generic W5N files share. Z_irep Exports this file. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
Open Scope Z_scope.

(* zlib's 1 << wbits (shl32) is 2 ^ wbits below 2^32 *)
Lemma shl32_1_pow : forall n, 0 <= n <= 15 -> shl32 1 n = 2 ^ n.
Proof.
  intros n Hn. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id. split.
  - apply Z.pow_nonneg. lia.
  - apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia | reflexivity].
Qed.

Lemma pow_wb_range : forall n, 8 <= n <= 15 -> 256 <= 2 ^ n <= 32768.
Proof.
  intros n Hn. split.
  - change 256 with (2 ^ 8). apply Z.pow_le_mono_r; lia.
  - change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.
