(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec BwStream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes ClStream SendItems SendGo SendGoLens SendGoWf SendTreeRT.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.


Print Assumptions send_tree_roundtrip.

(** ** 1. The permutation agreement (item (v-2)'s first half)

    The emitter sends [blcodes] three-bit lengths in [bl_order] order
    ([Trees.v:751]); the decoder reads them and scatters them back through
    [cl_order] ([DeflateSpec.v:528]).  The round trip needs the two
    permutations to be THE SAME, and they are the same nineteen entries in the
    same order — one written in [Z], one in [nat].  As a list equality this dies
    in milliseconds if either table is ever edited; as prose in a header it
    would not.  *)

Lemma bl_order_is_cl_order : map Z.of_nat cl_order = bl_order_l.
Proof. vm_compute. reflexivity. Qed.

Lemma bl_order_l_length : length bl_order_l = 19%nat.
Proof. reflexivity. Qed.

(** The form a proof consumes: unconditional, because [nth] and [Z.to_nat] are
    both total and agree on the out-of-range and negative cases. *)
Lemma bl_order_at : forall i,
  bl_order i = Z.of_nat (nth (Z.to_nat i) cl_order 0%nat).
Proof.
  intro i. unfold bl_order, zlist. rewrite <- bl_order_is_cl_order.
  exact (map_nth Z.of_nat cl_order 0%nat (Z.to_nat i)).
Qed.


Lemma repeat_nonnil : forall (p k : nat), (1 <= k)%nat -> repeat p k <> [].
Proof.
  intros p k Hk. destruct k as [|k']; [lia|]. cbn [repeat]. intro C. discriminate C.
Qed.

Lemma last_len_app_nonnil : forall acc xs,
  xs <> [] -> last_len (acc ++ xs) = last_len xs.
Proof.
  intros acc xs Hxs. unfold last_len. rewrite rev_app_distr.
  destruct (rev xs) as [|y t] eqn:E.
  - exfalso. apply Hxs.
    apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E.
    cbn [rev] in E. exact E.
  - reflexivity.
Qed.

Lemma CLWf_last_len_cong : forall items acc acc',
  last_len acc = last_len acc' -> CLWf acc items -> CLWf acc' items.
Proof.
  induction items as [|it tl IH]; intros acc acc' Hll H.
  - exact I.
  - destruct it as [l|p k|k|k]; cbn [CLWf] in H |- *.
    + destruct H as [Hl Htl]. split; [exact Hl|].
      apply (IH (acc ++ [l])); [|exact Htl].
      assert (Hne : [l] <> []) by (intro C; discriminate C).
      rewrite (last_len_app_nonnil acc [l] Hne),
              (last_len_app_nonnil acc' [l] Hne). reflexivity.
    + destruct H as [Hk [Hprev Htl]].
      split; [exact Hk|]. split; [rewrite <- Hll; exact Hprev|].
      apply (IH (acc ++ repeat p k)); [|exact Htl].
      assert (Hne : repeat p k <> []) by (apply repeat_nonnil; lia).
      rewrite (last_len_app_nonnil acc (repeat p k) Hne),
              (last_len_app_nonnil acc' (repeat p k) Hne). reflexivity.
    + destruct H as [Hk Htl]. split; [exact Hk|].
      apply (IH (acc ++ repeat 0%nat k)); [|exact Htl].
      assert (Hne : repeat 0%nat k <> []) by (apply repeat_nonnil; lia).
      rewrite (last_len_app_nonnil acc (repeat 0%nat k) Hne),
              (last_len_app_nonnil acc' (repeat 0%nat k) Hne). reflexivity.
    + destruct H as [Hk Htl]. split; [exact Hk|].
      apply (IH (acc ++ repeat 0%nat k)); [|exact Htl].
      assert (Hne : repeat 0%nat k <> []) by (apply repeat_nonnil; lia).
      rewrite (last_len_app_nonnil acc (repeat 0%nat k) Hne),
              (last_len_app_nonnil acc' (repeat 0%nat k) Hne). reflexivity.
Qed.

(** NEGATIVE CONTROL for the congruence: [CLWf] is NOT insensitive to [acc]
    outright — a [CRep] at the head reads [last_len acc] with no prior item to
    fix it, so the same item list is well formed under one accumulator and not
    under another.  Without this, the lemma above could be read as "the
    accumulator does not matter", which is exactly the reading that would make
    the cross-boundary case look free. *)
Example CLWf_does_depend_on_the_accumulator :
  CLWf [3%nat] [CRep 3%nat 4%nat] /\ ~ CLWf [5%nat] [CRep 3%nat 4%nat].
Proof.
  split.
  - cbn [CLWf]. split; [lia|]. split; [reflexivity|exact I].
  - intros [_ [Hprev _]]. cbn [last_len rev] in Hprev. discriminate Hprev.
Qed.


Theorem send_tree_stream_at_any_writer :
  forall t maxc cl blt maxcbl blc bits b,
  0 <= maxc <= 285 ->
  (forall i, 0 <= t_len t i) ->
  t_len t (maxc + 1) = 65535 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  LensOf blt cl -> BlcOf blc cl -> ValidLengths cl 7%nat ->
  AbsentBeyond cl maxcbl -> -1 <= maxcbl <= 288 ->
  cl_bits cl (send_tree_items t maxc) = Some bits ->
  bw_wf b ->
  bw_stream (send_tree t maxc (gen_codes blt maxcbl blc) b)
    = bw_stream b ++ bits
  /\ bw_wf (send_tree t maxc (gen_codes blt maxcbl blc) b).
Proof.
  intros t maxc cl blt maxcbl blc bits b
         Hmc Hnn Hguard Hlen15 Hlens Hblc HV Hab Hmcbl Hcb Hbw.
  rewrite (send_tree_emit t maxc (gen_codes blt maxcbl blc) b Hnn).
  exact (emit_items_bits cl blt maxcbl blc (send_tree_items t maxc) [] bits b
           Hlens Hblc HV Hab Hmcbl
           (send_tree_items_wf t maxc Hmc Hguard Hlen15) Hcb Hbw).
Qed.

Print Assumptions bl_order_at.
Print Assumptions CLWf_last_len_cong.
Print Assumptions send_tree_stream_at_any_writer.
