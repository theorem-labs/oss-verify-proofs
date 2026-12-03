(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2g — a call's start against its big twin's start (pc-inflate,           ; Z1's S2, piece 4)

    [more_start]: two calls from the same state and z_stream, the small one's input a prefix of the big one's and its
    room no larger, start More-related. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma aol_get : forall l i, arr_get (arr_of_list l) i = if (0 <=? i) && (i <? zlength l) then nth (Z.to_nat i) l 0 else 0.
Proof.
  intros l i. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0). unfold arr_inb.
  rewrite arr_len_make, arr_get_make, Z.add_0_l, Z.sub_0_r.
  destruct ((0 <=? i) && (i <? zlength l)) eqn:E; [| reflexivity]. rewrite andb_true_r. reflexivity.
Qed.

Lemma more_start : forall s zs (l1 l2 : list Z) ao1 ao2,
  firstn (length l1) l2 = l1 -> 0 <= ao1 <= ao2 -> zlength l2 < rt_bud -> ao2 < 2 ^ 64 ->
  More (zlength l2 - zlength l1) (ao2 - ao1) (call_start s (mkZCall l1 ao1 zs)) (call_start s (mkZCall l2 ao2 zs)).
Proof.
  intros s zs l1 l2 ao1 ao2 Hp Ho H2 Ha.
  assert (Hl : (length l1 <= length l2)%nat) by (rewrite <- Hp, length_firstn; lia).
  assert (Hz : zlength l1 <= zlength l2) by (unfold zlength; lia).
  pose proof (zlength_nonneg l1) as Z1.
  unfold call_start, LOAD, icall_of_zcall.
  constructor; cbn [w_s w_c w_r wset_r wset_s ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
    irset_ret irset_out irset_in ic_input ic_outbuf ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in
    ic_total_out ic_adler ic_data_type ic_msg zc_input zc_avail_out zc_strm]; try reflexivity; try lia.
  - intros i Hi. rewrite !aol_get. destruct (Z.leb_spec 0 i); [| lia].
    destruct (Z.ltb_spec i (zlength l1)); [| lia]. destruct (Z.ltb_spec i (zlength l2)); [| lia]. cbn [andb].
    rewrite <- Hp. rewrite nth_firstn. destruct (Nat.ltb_spec (Z.to_nat i) (length l1)) as [L | L]; [reflexivity|].
    unfold zlength in *. lia.
  - intros i. rewrite !arr_get_make. reflexivity.
Qed.

End RtBudS.
