(** * ZL2.D5Assembly — D5 (DH5) over the ten level faces, modulo D5d's blocks fact for levels 1..9.
    DRAFT (              ,           ).

    [DH5_rt] (ZL2.D5Compress2) ranges over levels -1..9. Level -1 is level 6 (deflateInit2 maps
    Z_DEFAULT_COMPRESSION first: D5Frame.zr_deflate_m1_6); level 0 is proved outright (RtL0ZD5.zr_l0z_j1); levels
    1..9 come from their D5LevelFace (RtL<L>ZD5) and D5d's [D5BlocksL L], the one named residual. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.DeclIface plain_halts.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D5Compress2 plain_halts.ZL2.D5Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  plain_halts.RtL0ZD5 ubsan_agrees.RtL1ZD5 ubsan_agrees.RtL2ZD5 ubsan_agrees.RtL3ZD5 ubsan_agrees.RtL4ZD5 ubsan_agrees.RtL5ZD5 ubsan_agrees.RtL6ZD5 ubsan_agrees.RtL7ZD5 ubsan_agrees.RtL8ZD5 ubsan_agrees.RtL9ZD5.
Import ListNotations.
Local Open Scope Z_scope.

(** D5d's residual, all levels at once. *)
Definition D5BlocksAll : Prop := forall L, 1 <= L <= 9 -> D5BlocksL L.

Theorem dh5_rt_of_blocks : D5BlocksAll -> DH5_rt.
Proof.
  intros HB X level Hb Hl Hn.
  assert (Hcap : zlen X <= 2 ^ 28) by exact Hn.
  assert (Hlev : forall L, 1 <= L <= 9 -> D5LevelFace L ->
            exists c, rt_compress2 X (rt_cbound (rlen X)) L = (RZ_OK, c) /\ J1Frame J1Zlib 15 c X).
  { intros L HL HF.
    destruct (d5_level_j1 L HF (HB L HL) X Hb Hcap) as (enc & Ez & HJ).
    exists enc. split; [exact (rt_compress2_of_zr_deflate L X enc Ez) | exact HJ]. }
  assert (Hcase : level = -1 \/ level = 0 \/ level = 1 \/ level = 2 \/ level = 3 \/ level = 4
                  \/ level = 5 \/ level = 6 \/ level = 7 \/ level = 8 \/ level = 9) by lia.
  destruct Hcase as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ] ] ] ] ] ].
  - destruct (d5_level_j1 6 RtL6ZD5.zr_l6z_d5face (HB 6 ltac:(lia)) X Hb Hcap) as (enc & Ez & HJ).
    exists enc. split; [|exact HJ].
    apply rt_compress2_of_zr_deflate. rewrite zr_deflate_m1_6. exact Ez.
  - destruct (RtL0ZD5.zr_l0z_j1 X Hb) as (enc & Ez & HJ).
    exists enc. split; [exact (rt_compress2_of_zr_deflate 0 X enc Ez) | exact HJ].
  - exact (Hlev 1 ltac:(lia) RtL1ZD5.zr_l1z_d5face).
  - exact (Hlev 2 ltac:(lia) RtL2ZD5.zr_l2z_d5face).
  - exact (Hlev 3 ltac:(lia) RtL3ZD5.zr_l3z_d5face).
  - exact (Hlev 4 ltac:(lia) RtL4ZD5.zr_l4z_d5face).
  - exact (Hlev 5 ltac:(lia) RtL5ZD5.zr_l5z_d5face).
  - exact (Hlev 6 ltac:(lia) RtL6ZD5.zr_l6z_d5face).
  - exact (Hlev 7 ltac:(lia) RtL7ZD5.zr_l7z_d5face).
  - exact (Hlev 8 ltac:(lia) RtL8ZD5.zr_l8z_d5face).
  - exact (Hlev 9 ltac:(lia) RtL9ZD5.zr_l9z_d5face).
Qed.

(** D5 for the zops instance whose compress2 / compressBound are RT's (mmap-port's D4b instance). *)
Theorem dh5_of_blocks : forall zo : zops,
  (forall X b l, c_compress2 zo X b l = rt_compress2 X b l) ->
  (forall n, c_bound zo n = rt_cbound n) ->
  D5BlocksAll -> DH5 zo.
Proof.
  intros zo HC HBd HB. exact (dh5_of_rt zo HC HBd (dh5_rt_of_blocks HB)).
Qed.
