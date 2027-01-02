(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                 (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * I3bL1.RtStall — piece (b3) of IH3 (iii), part 1: RT's bit reader starving on a short stream (pc-inflate,
              ;       ).

    The truncated one call ends inside the partial-flush mark: RT's NEEDBITS(3) at TYPEDO, or its table fetch at
    LEN on fewer than 7 zero bits, runs out of input. Here, on any reader:
    - [nb_starve]: inf_nb n leaves when the whole stream is shorter than n bits, having pulled every byte;
    - [fetch_starve0]: a table fetch leaves when the stream is all zeros, shorter than the bit count of the
      table's entry 0, having pulled every byte.
    Both keep the stream (ZBitsBridge.br_stream_pullbyte) and leave with no input left. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.BwStream Core.Spec.PngModel.ZBitsIn
  Core.Spec.PngModel.ZBitsBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


Lemma br_stream_length : forall b,
  length (br_stream b) = (Z.to_nat (br_bits b) + 8 * Z.to_nat (br_have b))%nat.
Proof.
  intros b. unfold br_stream. rewrite length_app, write_bits_length, bytes_bits_length, br_bytes_length.
  reflexivity.
Qed.

Lemma br_wf_pull : forall b b', br_wf b -> br_bits b <= 31 -> br_pullbyte b = Some b' -> br_wf b'.
Proof.
  intros b b' (Hbits & Hhold & Hhave & Hin) H31 H.
  unfold br_pullbyte in H. destruct (Z.eqb_spec (br_have b) 0) as [E|E]; [discriminate H|].
  injection H as <-. unfold br_wf. cbn [br_bits br_hold br_have br_in br_next].
  rewrite Z.shiftl_mul_pow2 in Hhold by lia. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l in *.
  pose proof (Hin (br_next b)) as Hi.
  assert (Hp : 0 < 2 ^ br_bits b) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  split; [lia|]. split; [nia|]. split; [lia | exact Hin].
Qed.

(** NEEDBITS(n) on a stream shorter than n bits: it pulls every byte and leaves. *)
Lemma nb_starve_go : forall f n b, br_wf b -> n <= 32 -> Z.of_nat (length (br_stream b)) < n ->
  (Z.to_nat (br_have b) <= f)%nat ->
  exists b', inf_nb_go f n b = NBLeave b' /\ br_wf b' /\ br_have b' = 0 /\ br_stream b' = br_stream b.
Proof.
  induction f as [|f IH]; intros n b Hwf Hn Hlt Hf.
  - pose proof Hwf as (Hb & _ & Hv & _). rewrite br_stream_length in Hlt.
    assert (Hv0 : br_have b = 0) by lia.
    assert (Hbn : br_bits b < n) by lia.
    cbn [inf_nb_go]. rewrite (proj2 (Z.ltb_lt _ _) Hbn).
    exists b. split; [reflexivity|]. split; [exact Hwf|]. split; [exact Hv0 | reflexivity].
  - pose proof Hwf as (Hb & _ & Hv & _). pose proof Hlt as Hlt'. rewrite br_stream_length in Hlt'.
    assert (Hbn : br_bits b < n) by lia.
    cbn [inf_nb_go]. rewrite (proj2 (Z.ltb_lt _ _) Hbn).
    destruct (br_pullbyte b) as [b'|] eqn:Ep.
    + pose proof (br_pullbyte_step b b' Ep) as (H1 & _ & _ & _).
      pose proof (br_stream_pullbyte b b' Hwf Ep) as Hs.
      destruct (IH n b' (br_wf_pull b b' Hwf ltac:(lia) Ep) Hn ltac:(rewrite Hs; exact Hlt) ltac:(rewrite H1; lia))
        as (b2 & E2 & W2 & V2 & S2).
      exists b2. split; [exact E2|]. split; [exact W2|]. split; [exact V2 | rewrite S2; exact Hs].
    + apply br_pullbyte_none in Ep.
      exists b. split; [reflexivity|]. split; [exact Hwf|]. split; [exact Ep | reflexivity].
Qed.

Lemma nb_starve : forall n b, br_wf b -> n <= 32 -> Z.of_nat (length (br_stream b)) < n ->
  exists b', inf_nb n b = NBLeave b' /\ br_wf b' /\ br_have b' = 0 /\ br_stream b' = br_stream b.
Proof.
  intros n b Hwf Hn Hlt. unfold inf_nb.
  pose proof Hwf as (Hb & _ & Hv & _). pose proof Hlt as Hlt'. rewrite br_stream_length in Hlt'.
  apply nb_starve_go; [exact Hwf | exact Hn | exact Hlt | lia].
Qed.

(** ** All-zero streams *)

Lemma read_bits_zeros : forall n rest, read_bits n (repeat false n ++ rest) = Some (0, rest).
Proof.
  induction n as [|n IH]; intros rest; [reflexivity|].
  cbn [repeat app read_bits]. rewrite IH. reflexivity.
Qed.

Lemma write_bits_zero : forall n v, 0 <= v < 2 ^ Z.of_nat n -> write_bits n v = repeat false n -> v = 0.
Proof.
  intros n v Hv E.
  pose proof (read_bits_write_bits n v [] Hv) as R. rewrite E, read_bits_zeros in R.
  injection R as R. symmetry. exact R.
Qed.

Lemma repeat_app_inv : forall (a : bool) n l1 l2, l1 ++ l2 = repeat a n ->
  l1 = repeat a (length l1) /\ l2 = repeat a (length l2).
Proof.
  intros a n. induction n as [|n IH]; intros l1 l2 E.
  - destruct l1, l2; try discriminate E. split; reflexivity.
  - destruct l1 as [|x l1].
    + cbn [app] in E. split; [reflexivity|]. rewrite E, repeat_length. reflexivity.
    + cbn [app repeat] in E. injection E as Ex El. destruct (IH l1 l2 El) as (A & B).
      split; [cbn [length repeat]; rewrite Ex, <- A; reflexivity | exact B].
Qed.

(** A reader whose stream is all zeros holds 0. *)
Lemma hold_zero : forall b, br_wf b -> br_stream b = repeat false (length (br_stream b)) -> br_hold b = 0.
Proof.
  intros b (Hb & Hh & _ & _) E. unfold br_stream in E.
  destruct (repeat_app_inv false _ _ _ E) as (A & _).
  rewrite write_bits_length in A.
  apply (write_bits_zero (Z.to_nat (br_bits b))); [| exact A].
  rewrite Z.shiftl_mul_pow2 in Hh by lia. rewrite Z2Nat.id by lia. lia.
Qed.

(** A table fetch on an all-zero stream shorter than entry 0's bit count: it pulls every byte and leaves. *)
Lemma fetch_starve0_go : forall f (t : ztbl) nb b, br_wf b -> 0 <= nb ->
  br_stream b = repeat false (length (br_stream b)) ->
  Z.of_nat (length (br_stream b)) < c_bits (t 0) -> c_bits (t 0) <= 32 ->
  (Z.to_nat (br_have b) < f)%nat ->
  exists b', inf_fetch_go f t nb b = FetchLeave b' /\ br_wf b' /\ br_have b' = 0 /\ br_stream b' = br_stream b.
Proof.
  induction f as [|f IH]; intros t nb b Hwf Hnb Hz Hlt H32 Hf; [lia|].
  pose proof Hwf as (Hb & _ & Hv & _). pose proof Hlt as Hlt'. rewrite br_stream_length in Hlt'.
  cbn [inf_fetch_go].
  assert (H0 : br_bits_of nb b = 0) by (unfold br_bits_of; rewrite (hold_zero b Hwf Hz); apply Z.land_0_l).
  assert (Hlb : br_bits b < c_bits (t 0)) by lia.
  rewrite H0. rewrite (proj2 (Z.leb_gt (c_bits (t 0)) (br_bits b)) Hlb).
  destruct (br_pullbyte b) as [b'|] eqn:Ep.
  - pose proof (br_pullbyte_step b b' Ep) as (H1 & _ & _ & _).
    pose proof (br_stream_pullbyte b b' Hwf Ep) as Hs.
    assert (Hv0 : br_have b <> 0) by (intros E; apply br_pullbyte_none in E; congruence).
    destruct (IH t nb b' (br_wf_pull b b' Hwf ltac:(lia) Ep) Hnb ltac:(rewrite Hs; exact Hz)
                ltac:(rewrite Hs; exact Hlt) H32 ltac:(rewrite H1; lia)) as (b2 & E2 & W2 & V2 & S2).
    exists b2. split; [exact E2|]. split; [exact W2|]. split; [exact V2 | rewrite S2; exact Hs].
  - apply br_pullbyte_none in Ep.
    exists b. split; [reflexivity|]. split; [exact Hwf|]. split; [exact Ep | reflexivity].
Qed.

Lemma fetch_starve0 : forall (t : ztbl) nb b, br_wf b -> 0 <= nb ->
  br_stream b = repeat false (length (br_stream b)) ->
  Z.of_nat (length (br_stream b)) < c_bits (t 0) -> c_bits (t 0) <= 32 ->
  exists b', inf_fetch t nb b = FetchLeave b' /\ br_wf b' /\ br_have b' = 0 /\ br_stream b' = br_stream b.
Proof.
  intros t nb b Hwf Hnb Hz Hlt H32. unfold inf_fetch.
  apply fetch_starve0_go; [exact Hwf | exact Hnb | exact Hz | exact Hlt | exact H32 | lia].
Qed.

End RtBudS.
