(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_TabM4p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_TabM4 (       ): TABLE's rerun equation when in() serves inside the order loop (model only). The rerun
   on the refilled input passes NEEDBITS(14), the counts and the check as the first run did and reaches the order loop's
   leaving trip with in()'s bytes unread behind it (ll1_replay_b: IbA_TabM2.ll1_replay with the trips left counted).
   The zero fill and the CODES table never ask for input, so a leave of back_table_am's tail is a leave of the order
   loop. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section TabM4.
Local Open Scope am_scope.

(** ll1_replay, with the trips the leaving state still needs within the fuel the rerun reaches it with *)
Lemma ll1_replay_b : forall (k : nat) (e : list Z) (w w1 w2 : iw),
  lenlens_while1 k w = ALeave w1 -> xrel e w w2 -> 0 <= ir_bits (w_r w) ->
  0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 -> is_ncode (w_s w) - is_have (w_s w) <= Z.of_nat k ->
  exists (k' : nat) (w1' : iw), lenlens_while1 k w2 = lenlens_while1 (S k') w1' /\ xrel e w1 w1'
    /\ is_ncode (w_s w1) - is_have (w_s w1) <= Z.of_nat (S k').
Proof.
  induction k as [|k IH]; intros e w w1 w2 HL X Hb Hh0 Hnc Hk.
  { rewrite ll1_zero in HL. discriminate HL. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hh.
  2: { rewrite (ll1_exit0 k w Hh) in HL. discriminate HL. }
  pose proof (proj1 (Z.ltb_lt _ _) Hh) as Hlt.
  destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
  - rewrite (ll1_trip0 k w w' Hh HN) in HL.
    destruct (mono_NEEDBITS 3 e w w2 tt w' X HN) as (w2' & HN2 & X').
    assert (Hb' : 3 <= ir_bits (w_r w') /\ w_s w' = w_s w).
    { destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
      - assert (H1 : ir_have (w_r w) <> 0).
        { intro H0. rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN. }
        rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. injection HN as <-.
        split; [|reflexivity]. unfold pull1. cbn [w_r wset_r ir_bits]. rewrite wrap32_id by lia. lia.
      - rewrite (tb_needbits3_noop w B) in HN. injection HN as <-. split; [exact B | reflexivity]. }
    destruct Hb' as (Hb' & Es).
    assert (Hs2 : w_s w2 = w_s w) by (destruct X as (E & _); exact (erase_s _ _ E)).
    assert (Hh2 : (is_have (w_s w2) <? is_ncode (w_s w2)) = true) by (rewrite Hs2; exact Hh).
    rewrite (ll1_trip0 k w2 w2' Hh2 HN2).
    assert (Lh : is_have (w_s (ll1_w w')) = is_have (w_s w) + 1).
    { unfold ll1_w. cbn [w_s is_have iset_have]. rewrite Es. apply wrap32_id. lia. }
    assert (Lnc : is_ncode (w_s (ll1_w w')) = is_ncode (w_s w)).
    { change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')). rewrite Es. reflexivity. }
    apply (IH e (ll1_w w') w1 (ll1_w w2') HL (xrel_ll1_w e w' w2' X')).
    + unfold ll1_w. cbn [w_r ir_bits irset_bits]. rewrite wrap32_mod.
      pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)). lia.
    + rewrite Lh. lia.
    + rewrite Lnc. exact Hnc.
    + rewrite Lh, Lnc. rewrite Nat2Z.inj_succ in Hk. lia.
  - destruct (needbits3_leave_inv w w' Hb HN) as (-> & H0 & B3).
    rewrite (ll1_leave0 k w w Hh HN) in HL. injection HL as <-.
    exists k, w2. split; [reflexivity|]. split; [exact X | exact Hk].
  - exfalso. destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
    + destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      * rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
      * rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. discriminate HN.
    + rewrite (tb_needbits3_noop w B) in HN. discriminate HN.
Qed.

(** the zero fill and the CODES table run to the end *)
Lemma ll2_run : forall (k : nat) (w : iw), exists w', lenlens_while2 k w = ARun tt w'.
Proof.
  induction k as [|k IH]; intros w.
  - exists w. reflexivity.
  - destruct (is_have (w_s w) <? 19) eqn:Hh.
    + rewrite (ll2_trip0 k w Hh). apply IH.
    + exists w. exact (ll2_exit0 k w Hh).
Qed.

Lemma tab_it_run : forall w, exists c w', tab_it w = ARun c w'.
Proof.
  intros w. destruct (Z.eq_dec (fst (fst (fst (fst (tab_itr w))))) 0) as [E|E].
  - eexists. eexists. exact (tab_it_ok w E).
  - eexists. eexists. exact (tab_it_bad w E).
Qed.

Lemma tab_z_run : forall w, exists c w', tab_z w = ARun c w'.
Proof.
  intros w. rewrite tab_z_eq. destruct (ll2_run 19 w) as (w' & E). unfold abind. rewrite E. apply tab_it_run.
Qed.

(** a leave after the counts is the order loop's *)
Lemma tab_chk_leave : forall w wl, tab_chk w = ALeave wl ->
  ((286 <? is_nlen (w_s w)) || (30 <? is_ndist (w_s w))) = false /\ lenlens_while1 19 (tab_h0 w) = ALeave wl.
Proof.
  intros w wl H. destruct ((286 <? is_nlen (w_s w)) || (30 <? is_ndist (w_s w))) eqn:Ec.
  - rewrite (tab_chk_bad w Ec) in H. discriminate H.
  - split; [reflexivity|]. rewrite (tab_chk_ok w Ec) in H. unfold abind in H.
    destruct (lenlens_while1 19 (tab_h0 w)) as [[] w4 | w4 | rc w4] eqn:E1.
    + destruct (tab_z_run w4) as (c & w5 & E5). rewrite E5 in H. discriminate H.
    + injection H as ->. reflexivity.
    + discriminate H.
Qed.

Lemma bitsv4_lt : forall h, 0 <= BITSv h 4 < 16.
Proof.
  intros h. unfold BITSv. change (zmask 4) with (Z.ones 4). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (wrap32 h) (2 ^ 4) ltac:(lia)). lia.
Qed.

(** back_table_am after NEEDBITS(14): the counts' state, or NEEDBITS(14)'s leave *)
Lemma tab_am_after : forall w w3, NEEDBITS 14 w = ARun tt w3 -> back_table_am w = tab_chk (tab_hw w3).
Proof. intros w w3 HN. rewrite tab_am_split, HN. reflexivity. Qed.
Lemma tab_am_leaveN : forall w w2, NEEDBITS 14 w = ALeave w2 -> back_table_am w = ALeave w2.
Proof. intros w w2 HN. rewrite tab_am_split, HN. reflexivity. Qed.

(** the order loop's start after the counts *)
Lemma tab_h0hw_bits : forall w, 0 <= ir_bits (w_r (tab_h0 (tab_hw w))).
Proof.
  intros w. unfold tab_h0, tab_hw. cbn [w_r wset_s ir_bits irset_bits irset_hold]. rewrite wrap32_mod.
  match goal with |- 0 <= ?x mod ?m => pose proof (Z.mod_pos_bound x m ltac:(lia)); lia end.
Qed.
Lemma tab_h0hw_ncode : forall w, is_ncode (w_s (tab_h0 (tab_hw w))) <= 19.
Proof.
  intros w. unfold tab_h0, tab_hw. cbn [w_s wset_s is_ncode iset_have iset_ncode iset_ndist iset_nlen].
  match goal with |- context [BITSv ?h 4] => pose proof (bitsv4_lt h) end. lia.
Qed.

(** the rerun after in() serves in the order loop: back at the leaving trip, in()'s bytes behind *)
Lemma tab_rerun_O : forall (w w3 wl : iw) (bs : list Z),
  NEEDBITS 14 w = ARun tt w3 -> tab_chk (tab_hw w3) = ALeave wl ->
  0 <= ir_have (w_r w) -> ir_have (w_r w) + zlength bs < 2 ^ 32 ->
  exists (k : nat) (wl' : iw), back_table_am (refill w bs) = abind (lenlens_while1 (S k)) (fun _ => tab_z) wl'
    /\ xrel bs wl wl' /\ is_ncode (w_s wl) - is_have (w_s wl) <= Z.of_nat (S k).
Proof.
  intros w w3 wl bs HN HC Hh Hlen.
  pose proof (xrel_refill w bs Hh Hlen) as X.
  destruct (mono_NEEDBITS 14 bs w (refill w bs) tt w3 X HN) as (w3' & HN' & X3).
  rewrite tab_am_split, HN'. cbv beta iota.
  destruct (tab_chk_leave _ _ HC) as (Ec & HL).
  pose proof (xrel_tab_hw bs w3 w3' X3) as Xh.
  pose proof (xrel_tab_h0 bs _ _ Xh) as X0.
  assert (Es : w_s (tab_hw w3') = w_s (tab_hw w3)) by (destruct Xh as (E & _); exact (erase_s _ _ E)).
  rewrite (tab_chk_ok (tab_hw w3') ltac:(rewrite Es; exact Ec)).
  pose proof (tab_h0hw_bits w3) as Hb0. pose proof (tab_h0hw_ncode w3) as Hnc.
  assert (Hz : is_have (w_s (tab_h0 (tab_hw w3))) = 0) by reflexivity.
  destruct (ll1_replay_b 19 bs (tab_h0 (tab_hw w3)) wl (tab_h0 (tab_hw w3')) HL X0 Hb0 ltac:(lia) Hnc
              ltac:(rewrite Hz; change (Z.of_nat 19) with 19; lia)) as (k & wl' & E1 & Xl & Bd).
  exists k, wl'. split; [| split; [exact Xl | exact Bd]].
  unfold abind. rewrite E1. reflexivity.
Qed.
End TabM4.
