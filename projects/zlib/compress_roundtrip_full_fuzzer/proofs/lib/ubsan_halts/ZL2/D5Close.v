(** * ZL2.D5Close — D5 (DH5) CLOSED: DH5_rt and DH5 for RT's zops instance, with D5d's blocks fact discharged at
    every level 1..9 (RtL<L>ZD5B, through mmap-port's D5dBody.body_blocks_ok). DRAFT (              ,           ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_halts.ZL2.D5Compress2 plain_halts.ZL2.D5Frame ubsan_halts.ZL2.D5Assembly.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  plain_halts.RtL1ZD5B plain_halts.RtL2ZD5B plain_halts.RtL3ZD5B plain_halts.RtL4ZD5B plain_halts.RtL5ZD5B plain_halts.RtL6ZD5B plain_halts.RtL7ZD5B plain_halts.RtL8ZD5B plain_halts.RtL9ZD5B.
Local Open Scope Z_scope.

Theorem d5_blocks_all : D5BlocksAll.
Proof.
  intros L HL.
  assert (H : L = 1 \/ L = 2 \/ L = 3 \/ L = 4 \/ L = 5 \/ L = 6 \/ L = 7 \/ L = 8 \/ L = 9) by lia.
  destruct H as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ] ] ] ].
  - exact RtL1ZD5B.zr_l1z_d5blocks.
  - exact RtL2ZD5B.zr_l2z_d5blocks.
  - exact RtL3ZD5B.zr_l3z_d5blocks.
  - exact RtL4ZD5B.zr_l4z_d5blocks.
  - exact RtL5ZD5B.zr_l5z_d5blocks.
  - exact RtL6ZD5B.zr_l6z_d5blocks.
  - exact RtL7ZD5B.zr_l7z_d5blocks.
  - exact RtL8ZD5B.zr_l8z_d5blocks.
  - exact RtL9ZD5B.zr_l9z_d5blocks.
Qed.

(** D5 on RT's functions: compress2 at every level -1..9, every byte input under RT_INPUT_CAP, writes J1's zlib
    frame at window 15. *)
Theorem dh5_rt_holds : DH5_rt.
Proof. exact (dh5_rt_of_blocks d5_blocks_all). Qed.

(** D5 for the zops instance whose compress2 / compressBound are RT's (mmap-port's D4b instance). *)
Theorem dh5_holds : forall zo : zops,
  (forall X b l, c_compress2 zo X b l = rt_compress2 X b l) ->
  (forall n, c_bound zo n = rt_cbound n) ->
  DH5 zo.
Proof. intros zo HC HB. exact (dh5_of_blocks zo HC HB d5_blocks_all). Qed.
