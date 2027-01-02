(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_TabM3p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_TabM3 (       ): TABLE's model after the order loop: the zero fill one trip at a time (no continuation),
   and the fact inflate_table(CODES) needs of the code lengths: lens[0..18] are 3-bit values. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section TabM3.
Local Open Scope am_scope.

Lemma ll2_trip0 : forall (k : nat) (w : iw),
  (is_have (w_s w) <? 19) = true -> lenlens_while2 (S k) w = lenlens_while2 k (ll2_w w).
Proof.
  intros k w Hh. cbn [lenlens_while2]. cbv beta iota delta [abind gs]. rewrite Hh.
  cbv beta iota zeta delta [set_lens us wset_s w_s w_r w_c ll2_w]. reflexivity.
Qed.
Lemma ll2_exit0 : forall (k : nat) (w : iw), (is_have (w_s w) <? 19) = false -> lenlens_while2 (S k) w = ARun tt w.
Proof. intros k w Hh. cbn [lenlens_while2]. cbv beta iota delta [abind gs]. rewrite Hh. reflexivity. Qed.

(* the order table's entries are slots 0..18 (as IbA_Tab2.ib_order_range; this file stays machine-free) *)
Lemma ord_range : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [intro HH; discriminate HH | reflexivity]|]).
  subst i. vm_compute; split; [intro HH; discriminate HH | reflexivity].
Qed.

(* ... and every slot 0..18 is order[j] for some j < 19 *)
Lemma ord_onto : forall i, 0 <= i < 19 -> exists j, 0 <= j < 19 /\ arr_get order_a j = i.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]]]]].
  - exists 3. split; [lia | reflexivity].
  - exists 17. split; [lia | reflexivity].
  - exists 15. split; [lia | reflexivity].
  - exists 13. split; [lia | reflexivity].
  - exists 11. split; [lia | reflexivity].
  - exists 9. split; [lia | reflexivity].
  - exists 7. split; [lia | reflexivity].
  - exists 5. split; [lia | reflexivity].
  - exists 4. split; [lia | reflexivity].
  - exists 6. split; [lia | reflexivity].
  - exists 8. split; [lia | reflexivity].
  - exists 10. split; [lia | reflexivity].
  - exists 12. split; [lia | reflexivity].
  - exists 14. split; [lia | reflexivity].
  - exists 16. split; [lia | reflexivity].
  - exists 18. split; [lia | reflexivity].
  - exists 0. split; [lia | reflexivity].
  - exists 1. split; [lia | reflexivity].
  - exists 2. split; [lia | reflexivity].
Qed.

(** the order loop's code lengths are 3-bit values, the zero fill's 0 *)
Definition lens7 (s : inflate_state) : Prop :=
  forall j, 0 <= j < is_have s -> 0 <= arr_get (is_lens s) (arr_get order_a j) <= 7.

Lemma lens7_set : forall (L : arr) (h x : Z),
  arr_len L = 320 -> 0 <= h < 19 ->
  (forall j, 0 <= j < h -> 0 <= arr_get L (arr_get order_a j) <= 7) -> 0 <= x <= 7 ->
  forall j, 0 <= j < h + 1 -> 0 <= arr_get (arr_set L (arr_get order_a h) x) (arr_get order_a j) <= 7.
Proof.
  intros L h x HL Hh HP Hx j Hj. pose proof (ord_range h Hh) as Rh.
  destruct (Z.eq_dec (arr_get order_a j) (arr_get order_a h)) as [E|E].
  - rewrite E, arr_get_set_same by lia. exact Hx.
  - rewrite arr_get_set_other by (intro E'; apply E; symmetry; exact E'). apply HP.
    destruct (Z.eq_dec j h) as [->|Ne]; [contradiction|lia].
Qed.

Lemma wrap16_bits3 : forall h, 0 <= wrap16 (BITSv h 3) <= 7.
Proof.
  intros h. unfold BITSv. change (zmask 3) with (Z.ones 3). rewrite (Z.land_ones (wrap32 h) 3) by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (wrap32 h) (2 ^ 3) ltac:(lia)).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma lens7_ll1 : forall w, arr_len (is_lens (w_s w)) = 320 -> 0 <= is_have (w_s w) < 19 -> lens7 (w_s w) ->
  lens7 (w_s (ll1_w w)) /\ arr_len (is_lens (w_s (ll1_w w))) = 320.
Proof.
  intros w HL Hh HP. unfold ll1_w, lens7. cbn [w_s is_lens is_have iset_have iset_lens].
  rewrite wrap32_id by lia. split; [|rewrite arr_len_set; exact HL].
  apply lens7_set; [exact HL | exact Hh | exact HP | apply wrap16_bits3].
Qed.
Lemma lens7_ll2 : forall w, arr_len (is_lens (w_s w)) = 320 -> 0 <= is_have (w_s w) < 19 -> lens7 (w_s w) ->
  lens7 (w_s (ll2_w w)) /\ arr_len (is_lens (w_s (ll2_w w))) = 320.
Proof.
  intros w HL Hh HP. unfold ll2_w, lens7. cbn [w_s is_lens is_have iset_have iset_lens].
  rewrite wrap32_id by lia. split; [|rewrite arr_len_set; exact HL].
  apply lens7_set; [exact HL | exact Hh | exact HP | change (wrap16 0) with 0; lia].
Qed.

(* at have = 19 every slot 0..18 holds a 3-bit value *)
Lemma lens7_all : forall s, is_have s = 19 -> lens7 s -> forall i, 0 <= i < 19 -> 0 <= arr_get (is_lens s) i <= 7.
Proof.
  intros s Hh HP i Hi. destruct (ord_onto i Hi) as (j & Hj & <-). apply HP. lia.
Qed.
End TabM3.
