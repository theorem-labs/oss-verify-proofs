(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_ClM2p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_ClM2 (       ): CODELENS's model trip count (no machine). A trip that goes on (codelens_body answering
   true) raises have by at least one: NEEDBITS and the decode leave the state alone, a literal adds 1, a repeat adds
   copy >= 3. So back_codelens's 321 trips are enough for nlen + ndist <= 316. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClM2.
Local Open Scope am_scope.

Lemma pullbyte_ws : forall w w', PULLBYTE w = ARun tt w' -> w_s w' = w_s w.
Proof.
  intros w w' H. unfold PULLBYTE in H. destruct (ir_have (w_r w) =? 0); [discriminate H|].
  injection H as <-. reflexivity.
Qed.

Lemma needbits_ws : forall (k : nat) (n : Z) (w w' : iw), NEEDBITS_k k n w = ARun tt w' -> w_s w' = w_s w.
Proof.
  induction k as [|k IH]; intros n w w' H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [NEEDBITS_k] in H. cbv beta iota delta [abind gr aret] in H.
    destruct (ir_bits (w_r w) <? n).
    + destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:E; try discriminate H.
      rewrite (IH n w1 w' H). exact (pullbyte_ws w w1 E).
    + injection H as <-. reflexivity.
Qed.

Lemma decode_ws : forall (k : nat) (p : codeptr) (idx need : Z -> Z) (w wd : iw) (here : Z),
  DECODE_k k p idx need w = ARun here wd -> w_s wd = w_s w.
Proof.
  induction k as [|k IH]; intros p idx need w wd here H.
  - cbn in H. injection H as _ <-. reflexivity.
  - cbn [DECODE_k] in H. cbv beta iota delta [abind HOLD gr gs aret] in H.
    destruct (need (code_at (w_s w) p (idx (ir_hold (w_r w)))) <=? ir_bits (w_r w)).
    + injection H as _ <-. reflexivity.
    + destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:E; try discriminate H.
      rewrite (IH p idx need w1 wd here H). exact (pullbyte_ws w w1 E).
Qed.

Lemma bitsv_nonneg : forall h n, 0 <= n -> 0 <= BITSv h n.
Proof.
  intros h n Hn. unfold BITSv. apply Z.land_nonneg. left. unfold wrap32.
  apply Z.land_nonneg. right. lia.
Qed.

(** a repeat's NEEDBITS part: copy >= 3, the state as it was *)
Lemma cl_need_some : forall here w w3 len copy, cl_need here w = ARun (Some (len, copy)) w3 ->
  3 <= copy /\ w_s w3 = w_s w.
Proof.
  intros here w w3 len copy H. unfold cl_need in H.
  destruct (code_val here =? 16); [|destruct (code_val here =? 17)];
    unfold abind at 1 in H; destruct (NEEDBITS _ w) as [[] w2 | w2 | rc w2] eqn:EN; try discriminate H;
    pose proof (needbits_ws 8 _ w w2 EN) as Es.
  - destruct w2 as [s2 c2 r2]. cbv beta iota delta [abind DROPBITS ur gs BITS gr aret wset_r w_s w_c w_r] in H.
    cbn [w_s] in Es.
    destruct (is_have s2 =? 0); cbv beta iota delta [go_bad set_msg set_mode uc us abind aret] in H;
      [discriminate H|].
    injection H as Hl Hc <-. split; [rewrite <- Hc; match goal with |- 3 <= 3 + BITSv ?h ?n =>
      pose proof (bitsv_nonneg h n ltac:(lia)); lia end|].
    exact Es.
  - cbv beta iota delta [abind DROPBITS ur gs BITS gr aret] in H.
    injection H as Hl Hc <-. split; [rewrite <- Hc; match goal with |- 3 <= 3 + BITSv ?h ?n =>
      pose proof (bitsv_nonneg h n ltac:(lia)); lia end|].
    cbn [w_s wset_r]. exact Es.
  - cbv beta iota delta [abind DROPBITS ur gs BITS gr aret] in H.
    injection H as Hl Hc <-. split; [rewrite <- Hc; match goal with |- 3 <= 11 + BITSv ?h ?n =>
      pose proof (bitsv_nonneg h n ltac:(lia)); lia end|].
    cbn [w_s wset_r]. exact Es.
Qed.

(** a trip that goes on raises have *)
Lemma codelens_body_have : forall w w', 0 <= is_have (w_s w) < 320 -> is_nlen (w_s w) + is_ndist (w_s w) <= 316 ->
  codelens_body w = ARun true w' ->
  is_have (w_s w) < is_have (w_s w') /\ is_nlen (w_s w') = is_nlen (w_s w) /\ is_ndist (w_s w') = is_ndist (w_s w).
Proof.
  intros w w' Hh Hnn H. rewrite codelens_body_eq in H. unfold abind at 1 in H.
  destruct (DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w) as [here wd | wl | rc wd] eqn:ED; try discriminate H.
  pose proof (decode_ws 8 _ _ _ w wd here ED) as Es.
  destruct (Z_lt_le_dec (code_val here) 16) as [Hlit|Hrep].
  - rewrite (rest_lit here wd Hlit) in H. injection H as <-.
    unfold litw, dropw. cbn [w_s wset_s wset_r is_have is_nlen is_ndist iset_have iset_lens]. rewrite Es.
    rewrite wrap32_id by lia. split; [lia | split; reflexivity].
  - rewrite (rest_rep here wd Hrep) in H. unfold abind at 1 in H.
    destruct (cl_need here wd) as [[[len copy]|] w3 | wl | rc w3] eqn:EC; try discriminate H.
    + destruct (cl_need_some here wd w3 len copy EC) as (Hc & Es3).
      destruct (Z_lt_le_dec (is_nlen (w_s w3) + is_ndist (w_s w3)) (is_have (w_s w3) + copy)) as [Hb|Hok].
      * rewrite (end_bad len copy w3 Hb) in H. discriminate H.
      * rewrite (end_ok len copy w3 Hok) in H. injection H as <-.
        cbn [w_s wset_s]. unfold rep_fillf. fold (fstep len).
        rewrite Es3, Es in Hok.
        destruct (Z_of_nat_complete copy ltac:(lia)) as [n En]. rewrite En in Hok, Hc |- *.
        rewrite loop_fill by (rewrite Es3, Es; lia). cbn [is_have is_nlen is_ndist iset_have iset_lens].
        rewrite Es3, Es. split; [lia | split; reflexivity].
Qed.

(** a trip that answers false (a repeat refused) leaves mode BAD *)
Lemma cl_need_none : forall here w w3, cl_need here w = ARun None w3 -> is_mode (w_s w3) = BAD.
Proof.
  intros here w w3 H. unfold cl_need in H.
  destruct (code_val here =? 16); [|destruct (code_val here =? 17)];
    unfold abind at 1 in H; destruct (NEEDBITS _ w) as [[] w2 | w2 | rc w2]; try discriminate H.
  (* 17 / 18 answer a count (Some), so discriminate closed them; 16 is left *)
  destruct w2 as [s2 c2 r2]. cbv beta iota delta [abind DROPBITS ur gs BITS gr aret wset_r w_s w_c w_r] in H.
  destruct (is_have s2 =? 0); cbv beta iota delta [go_bad set_msg set_mode uc us abind aret] in H; [|discriminate H].
  injection H as <-. reflexivity.
Qed.

Lemma codelens_body_false : forall w w', codelens_body w = ARun false w' -> is_mode (w_s w') = BAD.
Proof.
  intros w w' H. rewrite codelens_body_eq in H. unfold abind at 1 in H.
  destruct (DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w) as [here wd | wl | rc wd]; try discriminate H.
  destruct (Z_lt_le_dec (code_val here) 16) as [Hlit|Hrep].
  - rewrite (rest_lit here wd Hlit) in H. discriminate H.
  - rewrite (rest_rep here wd Hrep) in H. unfold abind at 1 in H.
    destruct (cl_need here wd) as [[[len copy]|] w3 | wl | rc w3] eqn:EC; try discriminate H.
    + destruct (Z_lt_le_dec (is_nlen (w_s w3) + is_ndist (w_s w3)) (is_have (w_s w3) + copy)) as [Hb|Hok].
      * rewrite (end_bad len copy w3 Hb) in H. injection H as <-. reflexivity.
      * rewrite (end_ok len copy w3 Hok) in H. discriminate H.
    + rewrite end_none in H. injection H as <-. exact (cl_need_none here wd w3 EC).
Qed.
End ClM2.
