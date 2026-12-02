(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): model facts for the composition of TABLE's steps (model only): the order loop keeps
   the code lengths 3-bit (J6BP/IbA_Tab8p.ll1_lens7) and, up to a leave, the mode and ncode (J6BP/IbA_Tab12p's
   ll1_leave_keeps); the order loop and the zero fill keep nlen and ndist (new: ASan's CODES return reads them). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(** the order loop keeps the code lengths 3-bit *)
Lemma ll1_lens7 : forall (k : nat) (w w1 : iw),
  lenlens_while1 k w = ARun tt w1 -> lens7 (w_s w) -> arr_len (is_lens (w_s w)) = 320 ->
  0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 -> 0 <= ir_bits (w_r w) ->
  lens7 (w_s w1) /\ arr_len (is_lens (w_s w1)) = 320 /\ is_ncode (w_s w1) = is_ncode (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR HL HLl Hh Hnc Hb.
  { rewrite ll1_zero in HR. injection HR as <-. auto. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      assert (Hh' : 0 <= is_have (w_s w') < 19) by (rewrite Es; apply Z.ltb_lt in Hlt; lia).
      destruct (lens7_ll1 w' ltac:(rewrite Es; exact HLl) Hh' ltac:(rewrite Es; exact HL)) as (HL' & HLl').
      destruct (IH (ll1_w w') w1 HR HL' HLl' ltac:(unfold ll1_w; cbn [w_s is_have iset_have]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (is_have (w_s w') + 1) (2 ^ 32) ltac:(lia)); lia)
                  ltac:(change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')); rewrite Es; exact Hnc)
                  ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                        pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia))
        as (P1 & P2 & P3).
      split; [exact P1|]. split; [exact P2|]. rewrite P3. change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')).
      rewrite Es. reflexivity.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. discriminate HR.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. injection HR as <-. auto.
Qed.

(** the order loop up to a leave keeps the code lengths 3-bit, ncode, the mode, nlen and ndist *)
Lemma ll1_leave_keeps : forall (k : nat) (w wl : iw),
  lenlens_while1 k w = ALeave wl -> lens7 (w_s w) -> arr_len (is_lens (w_s w)) = 320 ->
  0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 -> 0 <= ir_bits (w_r w) ->
  lens7 (w_s wl) /\ arr_len (is_lens (w_s wl)) = 320 /\ is_ncode (w_s wl) = is_ncode (w_s w)
  /\ is_mode (w_s wl) = is_mode (w_s w) /\ is_nlen (w_s wl) = is_nlen (w_s w) /\ is_ndist (w_s wl) = is_ndist (w_s w).
Proof.
  induction k as [|k IH]; intros w wl HR HL HLl Hh Hnc Hb.
  { rewrite ll1_zero in HR. discriminate HR. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      assert (Hh' : 0 <= is_have (w_s w') < 19) by (rewrite Es; apply Z.ltb_lt in Hlt; lia).
      destruct (lens7_ll1 w' ltac:(rewrite Es; exact HLl) Hh' ltac:(rewrite Es; exact HL)) as (HL' & HLl').
      destruct (IH (ll1_w w') wl HR HL' HLl' ltac:(unfold ll1_w; cbn [w_s is_have iset_have]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (is_have (w_s w') + 1) (2 ^ 32) ltac:(lia)); lia)
                  ltac:(change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')); rewrite Es; exact Hnc)
                  ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                        pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia))
        as (P1 & P2 & P3 & P4 & P5 & P6).
      change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')) in P3.
      change (is_mode (w_s (ll1_w w'))) with (is_mode (w_s w')) in P4.
      change (is_nlen (w_s (ll1_w w'))) with (is_nlen (w_s w')) in P5.
      change (is_ndist (w_s (ll1_w w'))) with (is_ndist (w_s w')) in P6.
      rewrite Es in P3, P4, P5, P6. auto 7.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. injection HR as <-.
      destruct (needbits3_leave_inv w w' Hb HN) as (-> & _ & _). auto 7.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. discriminate HR.
Qed.

(** nlen and ndist through the order loop and the zero fill *)
Lemma ll1_counts : forall (k : nat) (w w1 : iw), lenlens_while1 k w = ARun tt w1 -> 0 <= ir_bits (w_r w) ->
  is_nlen (w_s w1) = is_nlen (w_s w) /\ is_ndist (w_s w1) = is_ndist (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR Hb.
  { rewrite ll1_zero in HR. injection HR as <-. auto. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      destruct (IH (ll1_w w') w1 HR ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia)) as (P1 & P2).
      change (is_nlen (w_s (ll1_w w'))) with (is_nlen (w_s w')) in P1.
      change (is_ndist (w_s (ll1_w w'))) with (is_ndist (w_s w')) in P2.
      rewrite Es in P1, P2. auto.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. discriminate HR.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. injection HR as <-. auto.
Qed.

Lemma ll2_counts : forall (k : nat) (w w1 : iw), lenlens_while2 k w = ARun tt w1 ->
  is_nlen (w_s w1) = is_nlen (w_s w) /\ is_ndist (w_s w1) = is_ndist (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR.
  { cbn in HR. injection HR as <-. auto. }
  destruct (is_have (w_s w) <? 19) eqn:Hlt.
  - rewrite (ll2_trip0 k w Hlt) in HR. destruct (IH _ _ HR) as (P1 & P2). split; [exact P1 | exact P2].
  - rewrite (ll2_exit0 k w Hlt) in HR. injection HR as <-. auto.
Qed.
