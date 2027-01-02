(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZdHzSwitchU to the zlib scripted driver library. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz DeflateInvHash DeflateDeq
  DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdHzNewU ZdHzDefl0U.
Local Open Scope Z_scope.

Lemma wrap16_small : forall v, 0 <= v < 65536 -> wrap16 v = v.
Proof.
  intros v H. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.



Lemma hc_inv_inter' : forall (I1 I2 : Z -> Prop) str ws head prev hs,
  hc_inv I1 str ws head prev hs -> hc_inv I2 str ws head prev hs ->
  hc_inv (fun p => I1 p /\ I2 p) str ws head prev hs.
Proof.
  intros I1 I2 str ws head prev hs (A1 & A2 & A3) (B1 & B2 & B3).
  split; [| split].
  - intros p (P1 & _). exact (A1 p P1).
  - intros h Hh. destruct (A2 h Hh) as [E | E]; [left; exact E |].
    destruct (B2 h Hh) as [F | F]; [left; exact F | right; split; assumption].
  - intros p (P1 & P2) Hp. destruct (A3 p P1 Hp) as [E | E]; [left; exact E |].
    destruct (B3 p P2 Hp) as [F | F]; [left; exact F | right; split; assumption].
Qed.

 
Lemma slide_cell_in : forall (a : arr) n ws i, 0 <= n <= arr_len a -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = wrap16 (arr_get (pend_view 1 ws n a) i).
Proof.
  intros a n ws i Hn Hi. rewrite slide_hash_loop_cell by (try rewrite Z2Nat.id by lia; lia).
  replace ((0 <=? i) && (i <? n)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  rewrite pend_view_1_get. reflexivity.
Qed.

Lemma hc_inv_view_slide : forall (Ins : Z -> Prop) str ws head prev hs,
  hc_inv Ins str ws (pend_view 1 ws hs head) (pend_view 1 ws ws prev) hs ->
  0 < ws -> str <= 65536 -> 0 <= hs <= arr_len head -> ws <= arr_len prev ->
  hc_inv Ins str ws (slide_hash_loop (Z.to_nat hs) head hs ws) (slide_hash_loop (Z.to_nat ws) prev ws ws) hs.
Proof.
  intros Ins str ws head prev hs (H1 & H2 & H3) Wp Str Hs Lp.
  assert (WI : forall v, v = 0 \/ Ins v -> wrap16 v = v).
  { intros v [E | Iv]; apply wrap16_small; [lia | pose proof (H1 v Iv); lia]. }
  split; [exact H1 | split].
  - intros h Hh. rewrite (slide_cell_in head hs ws h Hs Hh).
    pose proof (H2 h Hh) as Q. rewrite (WI _ Q). exact Q.
  - intros p Ip Win.
    assert (Mi : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
    rewrite (slide_cell_in prev ws ws (p mod ws) ltac:(lia) Mi).
    pose proof (H3 p Ip Win) as Q. rewrite (WI _ Q). exact Q.
Qed.

Lemma prev_agree_view_slide : forall (Ins : Z -> Prop) str ws p1 p2,
  prev_agree Ins str ws (pend_view 1 ws ws p1) (pend_view 1 ws ws p2) ->
  0 < ws -> ws <= arr_len p1 -> ws <= arr_len p2 ->
  prev_agree Ins str ws (slide_hash_loop (Z.to_nat ws) p1 ws ws) (slide_hash_loop (Z.to_nat ws) p2 ws ws).
Proof.
  intros Ins str ws p1 p2 PA Wp L1 L2 p Ip Win.
  assert (Mi : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
  rewrite (slide_cell_in p1 ws ws (p mod ws) ltac:(lia) Mi), (slide_cell_in p2 ws ws (p mod ws) ltac:(lia) Mi).
  rewrite (PA p Ip Win). reflexivity.
Qed.



Lemma prev_agree_raw_slide : forall (Ins : Z -> Prop) str ws p1 p2,
  prev_agree Ins str ws p1 p2 ->
  0 < ws -> ws <= arr_len p1 -> ws <= arr_len p2 ->
  prev_agree Ins str ws (slide_hash_loop (Z.to_nat ws) p1 ws ws) (slide_hash_loop (Z.to_nat ws) p2 ws ws).
Proof.
  intros Ins str ws p1 p2 PA Wp L1 L2 p Ip Win.
  assert (Mi : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
  rewrite (slide_cell_in p1 ws ws (p mod ws) ltac:(lia) Mi), (slide_cell_in p2 ws ws (p mod ws) ltac:(lia) Mi).
  rewrite !pend_view_1_get, (PA p Ip Win). reflexivity.
Qed.

 
Lemma HZn_m1_slid : forall s1 s2, HZn s1 s2 -> ds_level s1 = 0 -> ds_matches s1 = 1 ->
  0 < ds_w_size s1 -> ds_strstart s1 <= 65536 ->
  0 <= ds_hash_size s1 <= arr_len (ds_head s1) -> ds_w_size s1 <= arr_len (ds_prev s1) ->
  ds_w_size s1 <= arr_len (ds_prev s2) ->
  exists Ins,
    hc_inv Ins (ds_strstart s1) (ds_w_size s1)
      (slide_hash_loop (Z.to_nat (ds_hash_size s1)) (ds_head s1) (ds_hash_size s1) (ds_w_size s1))
      (slide_hash_loop (Z.to_nat (ds_w_size s1)) (ds_prev s1) (ds_w_size s1) (ds_w_size s1)) (ds_hash_size s1)
    /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1)
         (slide_hash_loop (Z.to_nat (ds_w_size s1)) (ds_prev s1) (ds_w_size s1) (ds_w_size s1))
         (slide_hash_loop (Z.to_nat (ds_w_size s1)) (ds_prev s2) (ds_w_size s1) (ds_w_size s1)).
Proof.
  intros s1 s2 H L0 M1 Wp Str Hs Lp1 Lp2.
  destruct (H L0 ltac:(rewrite M1; lia)) as (Ins & HC & HB & HE & PA). rewrite M1 in HC.
  exists Ins. split; [| split; [exact HB | split; [exact HE|]]].
  - exact (hc_inv_view_slide _ _ _ _ _ _ HC Wp Str Hs Lp1).
  - exact (prev_agree_raw_slide _ _ _ _ _ PA Wp Lp1 Lp2).
Qed.
