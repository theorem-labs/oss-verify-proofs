(** * ZL2.D5Cap — D5c: the size fit's room inequality at RT_INPUT_CAP = 2^28. DRAFT (              ,           ).

    ZReproG6I.zr_room_shifts proves [5 * zr_hnblocks len <= len/4096 + len/16384 + len/2^25 + 7] for len < 2^26
    through q = len/16383 <= 4096. Up to 2^28 the inequality still holds (                       exhaustive over the
    16385 block boundaries, where the slack can drop; minimum 0 at len = 16383, as below 2^26): the len/2^25 term pays
    for the floors once q passes 4096. Proved here by splitting q into its 4096-wide quarters. *)

From Stdlib Require Import ZArith Lia.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6I.
Local Open Scope Z_scope.

Lemma zr_room_shifts28 : forall len, 0 <= len <= 2 ^ 28 ->
  5 * ZReproG6I.zr_hnblocks len <= len / 4096 + len / 16384 + len / 33554432 + 7.
Proof.
  intros len Hlen. unfold ZReproG6I.zr_hnblocks.
  change (2 ^ 28) with 268435456 in Hlen.
  pose proof (Z.div_mod len 16383 ltac:(lia)) as Hq. pose proof (Z.mod_pos_bound len 16383 ltac:(lia)) as Rq.
  pose proof (Z.div_mod len 4096 ltac:(lia)) as Ha. pose proof (Z.mod_pos_bound len 4096 ltac:(lia)) as Ra.
  pose proof (Z.div_mod len 16384 ltac:(lia)) as Hb. pose proof (Z.mod_pos_bound len 16384 ltac:(lia)) as Rb.
  pose proof (Z.div_mod len 33554432 ltac:(lia)) as Hc. pose proof (Z.mod_pos_bound len 33554432 ltac:(lia)) as Rc.
  set (q := len / 16383) in *. set (a := len / 4096) in *. set (b := len / 16384) in *. set (c := len / 33554432) in *.
  clearbody q a b c.
  assert (Q : 0 <= q <= 16385) by lia.
  destruct (Z.lt_ge_cases q 4096) as [Q1|Q1]; [lia|].
  destruct (Z.lt_ge_cases q 8192) as [Q2|Q2]; [lia|].
  destruct (Z.lt_ge_cases q 12288) as [Q3|Q3]; [lia|].
  lia.
Qed.

(** ZReproG6I.zr_room_bound at the 2^28 cap, in the [Z.shiftr] spelling [zr_deflate_bound] uses. *)
Lemma zr_room_bound28 : forall len, 0 <= len <= 2 ^ 28 ->
  len + 5 * ZReproG6I.zr_hnblocks len + 6 <= ZRepro.zr_deflate_bound 15 len.
Proof.
  intros len Hlen.
  unfold ZRepro.zr_deflate_bound, ZRepro.zr_wraplen.
  replace (15 <? 0) with false by reflexivity.
  replace (15 <? 15) with false by reflexivity.
  rewrite !Z.shiftr_div_pow2 by lia.
  replace (2 ^ 12) with 4096 by reflexivity.
  replace (2 ^ 14) with 16384 by reflexivity.
  replace (2 ^ 25) with 33554432 by reflexivity.
  pose proof (zr_room_shifts28 len Hlen) as Hr.
  lia.
Qed.
