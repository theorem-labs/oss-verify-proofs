(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlanOk — every plan plan_decode makes is [plan_ok] (RtM2MemDefs): one to eight steps of each kind,
      each step's in and out in 1 .. RT_PIECE_MAX, a deflate step's flush in 0 .. 5 and an inflate step's in 0 .. 6,
      and the settings run_init passes on C ints.
      Pure arithmetic on RtLoop's decoder; no premise on the input. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.UU_rt_plan_chainA
  Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UMemDefs.
Import ListNotations.
Local Open Scope Z_scope.

Lemma piece_of_range : forall c max, 0 < max -> 1 <= fst (piece_of c max) <= max.
Proof.
  intros c max H. unfold piece_of.
  destruct (rd8 c) as [s c1]. destruct (rd16 c1) as [v c2]. cbn [fst].
  pose proof (Z.mod_pos_bound (1 + Z.shiftr v (s mod 17) - 1) max H). lia.
Qed.

Lemma dflush_range : forall b, 0 <= dflush_of b <= 5.
Proof.
  intros b. unfold dflush_of.
  destruct (Z.to_nat (b mod 5)) as [|[|[|[|[|k]]]]]; cbn; unfold RZ_NO_FLUSH, RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH,
    RZ_FULL_FLUSH, RZ_BLOCK; try lia.
  destruct k; cbn; lia.
Qed.

Lemma iflush_range : forall b, 0 <= iflush_of b <= 6.
Proof.
  intros b. unfold iflush_of.
  destruct (Z.to_nat (b mod 5)) as [|[|[|[|[|k]]]]]; cbn; unfold RZ_NO_FLUSH, RZ_SYNC_FLUSH, RZ_BLOCK, RZ_TREES,
    RZ_FINISH; try lia.
  destruct k; cbn; lia.
Qed.

Lemma steps_ok : forall n fl c K, 5 <= K < 2 ^ 31 -> (forall b, 0 <= fl b <= K) ->
  Forall (fun st => step_ok st /\ st_flush st <= K) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl c K HK HF; cbn [steps_of]; [constructor|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:E1.
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2] eqn:E2.
  destruct (rd8 c2) as [f c3].
  destruct (steps_of n fl c3) as [rest c4] eqn:E4.
  cbn [fst]. constructor.
  - pose proof (piece_of_range c RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)) as R1. rewrite E1 in R1. cbn [fst] in R1.
    pose proof (piece_of_range c1 RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)) as R2. rewrite E2 in R2. cbn [fst] in R2.
    pose proof (HF f) as R3.
    unfold step_ok. cbn [st_in st_out st_flush]. unfold RT_PIECE_MAX in *. lia.
  - pose proof (IH fl c3 K HK HF) as H. rewrite E4 in H. exact H.
Qed.

Lemma Forall_nth_d : forall {A} (P : A -> Prop) (l : list A) k d, Forall P l -> P d -> P (nth k l d).
Proof.
  intros A P l. induction l as [|x l IH]; intros k d H Hd; destruct k; cbn; try exact Hd.
  - inversion H; assumption.
  - inversion H; subst. apply IH; assumption.
Qed.

(** the settings settings_decode makes are small ints *)
Lemma window_range : forall f b, 8 <= window_of f b <= 15.
Proof.
  intros f b. unfold window_of. pose proof (Z.mod_pos_bound b 8 ltac:(lia)). pose proof (Z.mod_pos_bound b 7 ltac:(lia)).
  destruct (f =? 0); lia.
Qed.

Lemma iwbits_range : forall f w b, 8 <= w <= 15 -> - 2 ^ 31 <= iwbits_of f w b < 2 ^ 31.
Proof.
  intros f w b H. unfold iwbits_of. cbv zeta.
  assert (HW0 : 8 <= (if (f =? 0) && (w <? 9) then 9 else w) <= 15) by (destruct ((f =? 0) && (w <? 9)); lia).
  revert HW0. generalize (if (f =? 0) && (w <? 9) then 9 else w). intros w0 HW0.
  pose proof (Z.mod_pos_bound b (16 - w0) ltac:(lia)).
  pose proof (Z.mod_pos_bound b (2 * (16 - w0 + 1)) ltac:(lia)).
  repeat match goal with |- context [if ?c then _ else _] => destruct c; cbv beta iota end; lia.
Qed.

(** deflate's windowBits: zlib 8..15, raw -15..-9, gzip 25..31 *)
Lemma wbits_ok : forall f b, 0 <= f <= 2 ->
  8 <= wbits_of f (window_of f b) <= 15 \/ -15 <= wbits_of f (window_of f b) <= -9
  \/ 25 <= wbits_of f (window_of f b) <= 31.
Proof.
  intros f b Hf. unfold wbits_of, window_of.
  pose proof (Z.mod_pos_bound b 8 ltac:(lia)). pose proof (Z.mod_pos_bound b 7 ltac:(lia)).
  destruct (Z.eqb_spec f 0), (Z.eqb_spec f 1), (Z.eqb_spec f 2); lia.
Qed.

(** inflate's windowBits, one of the forms inflateInit2_ takes *)
Lemma iwbits_ok : forall f w b, 0 <= f <= 2 -> 8 <= w <= 15 -> (f <> 0 -> 9 <= w) -> iset_ok (iwbits_of f w b).
Proof.
  intros f w b Hf Hw Hw9. unfold iwbits_of, iset_ok. cbv zeta.
  assert (HW0 : 9 <= (if (f =? 0) && (w <? 9) then 9 else w) <= 15).
  { destruct (Z.eqb_spec f 0), (Z.ltb_spec w 9); cbn [andb]; lia. }
  revert HW0. generalize (if (f =? 0) && (w <? 9) then 9 else w). intros w0 HW0.
  pose proof (Z.mod_pos_bound b (16 - w0) ltac:(lia)).
  pose proof (Z.mod_pos_bound b (2 * (16 - w0 + 1)) ltac:(lia)).
  destruct (Z.eqb_spec f 1); [lia|].
  destruct (Z.ltb_spec (16 - w0) (b mod (2 * (16 - w0 + 1)))); cbv beta iota.
  - destruct (Z.eqb_spec (b mod (2 * (16 - w0 + 1)) - (16 - w0 + 1)) 0); lia.
  - destruct (Z.eqb_spec (b mod (2 * (16 - w0 + 1))) 0); destruct (Z.eqb_spec f 2); lia.
Qed.

(** the settings settings_decode makes are small ints *)
Lemma settings_decode_ok : forall c, set_ok (fst (settings_decode c)).
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c0]; cbv beta iota. destruct (rd8 c0) as [b1 c1]; cbv beta iota.
  destruct (rd8 c1) as [b2 c2]; cbv beta iota. destruct (rd8 c2) as [b3 c3]; cbv beta iota.
  destruct (rd8 c3) as [b4 c4]; cbv beta iota. destruct (rd8 c4) as [b5 c5]; cbv beta iota.
  cbv zeta. unfold set_ok. cbn [fst s_level s_strategy s_wbits s_mem s_iwbits].
  pose proof (window_range (b2 mod 3) b3) as HW.
  pose proof (Z.mod_pos_bound b0 11 ltac:(lia)). pose proof (Z.mod_pos_bound b1 5 ltac:(lia)).
  pose proof (Z.mod_pos_bound b4 9 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 3 ltac:(lia)) as HF.
  unfold level_of, strategy_of.
  split; [lia|]. split; [lia|].
  split; [unfold wbits_of; destruct (b2 mod 3 =? 1); [lia| destruct (b2 mod 3 =? 2); lia]|].
  split; [lia|].
  split; [apply iwbits_range; exact HW|].
  split.
  - unfold dset_ok. split; [lia|]. split; [lia|]. split; [lia|]. apply wbits_ok. lia.
  - apply iwbits_ok; [lia| exact HW|]. intros HF0. unfold window_of.
    destruct (Z.eqb_spec (b2 mod 3) 0); [contradiction|]. pose proof (Z.mod_pos_bound b3 7 ltac:(lia)). lia.
Qed.

Theorem plan_decode_ok : forall c, plan_ok (fst (plan_decode c)).
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1] eqn:ES; cbv beta iota.
  assert (SOK : set_ok s) by (pose proof (settings_decode_ok c) as H; rewrite ES in H; exact H).
  destruct (rd8 c1) as [m c2]; cbv beta iota. destruct (rd8 c2) as [bd c3]; cbv beta iota.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4] eqn:E4; cbv beta iota.
  destruct (rd8 c4) as [bi c5]; cbv beta iota.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6] eqn:E6; cbv beta iota.
  unfold plan_ok. cbn [fst p_nd p_ni p_d p_i p_set].
  pose proof (steps_ok RT_STEPS dflush_of c3 5 ltac:(lia) ltac:(intros b; pose proof (dflush_range b); lia)) as HD.
  rewrite E4 in HD. cbn [fst] in HD.
  pose proof (steps_ok RT_STEPS iflush_of c5 6 ltac:(lia) iflush_range) as HI.
  rewrite E6 in HI. cbn [fst] in HI.
  assert (D5 : step_ok dflt_step /\ st_flush dflt_step <= 5)
    by (unfold step_ok, dflt_step, RZ_NO_FLUSH; cbn [st_in st_out st_flush]; lia).
  assert (D6 : step_ok dflt_step /\ st_flush dflt_step <= 6)
    by (unfold step_ok, dflt_step, RZ_NO_FLUSH; cbn [st_in st_out st_flush]; lia).
  pose proof (Z.mod_pos_bound bd 8 ltac:(lia)). pose proof (Z.mod_pos_bound bi 8 ltac:(lia)).
  split; [lia|]. split; [lia|].
  split; [intros k _; exact (proj1 (Forall_nth_d (fun st => step_ok st /\ st_flush st <= 5) ds k dflt_step HD D5))|].
  split; [intros k _; exact (proj1 (Forall_nth_d (fun st => step_ok st /\ st_flush st <= 6) is k dflt_step HI D6))|].
  split; [intros k _; exact (proj2 (Forall_nth_d (fun st => step_ok st /\ st_flush st <= 5) ds k dflt_step HD D5))|].
  cbn [p_set]. exact SOK.
Qed.
