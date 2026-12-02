(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_TabM2p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_TabM2 (       ): TABLE's model replay. When in() serves inside the order loop, the model re-runs
   back_table_am from its start on the longer input; IbMono6 carries every completed piece over (NEEDBITS(14), the
   counts, the check, each finished trip), and the rerun reaches the leaving trip with in()'s bytes unread: the C's
   state after the call. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section TabM2.
Local Open Scope am_scope.

(** the order loop without its continuation *)
Lemma ll1_trip0 : forall (k : nat) (w w' : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = true -> NEEDBITS 3 w = ARun tt w' ->
  lenlens_while1 (S k) w = lenlens_while1 k (ll1_w w').
Proof.
  intros k w w' Hh HN. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh, HN.
  cbv beta iota zeta delta [BITS gr set_lens us ur DROPBITS wset_s wset_r w_s w_r w_c ll1_w].
  reflexivity.
Qed.
Lemma ll1_leave0 : forall (k : nat) (w w' : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = true -> NEEDBITS 3 w = ALeave w' -> lenlens_while1 (S k) w = ALeave w'.
Proof.
  intros k w w' Hh HN. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh, HN. reflexivity.
Qed.
Lemma ll1_exit0 : forall (k : nat) (w : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = false -> lenlens_while1 (S k) w = ARun tt w.
Proof.
  intros k w Hh. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh. reflexivity.
Qed.
Lemma ll1_zero : forall w, lenlens_while1 O w = ARun tt w.
Proof. reflexivity. Qed.

(** the counts and one trip's body as AM pieces: replayable *)
Definition hdr_am : AM unit :=
  do v <- BITS 5 ; us (fun s => iset_nlen s (v + 257)) ;; DROPBITS 5 ;;
  do v <- BITS 5 ; us (fun s => iset_ndist s (v + 1)) ;; DROPBITS 5 ;;
  do v <- BITS 4 ; us (fun s => iset_ncode s (v + 4)) ;; DROPBITS 4.
Lemma hdr_am_run : forall w, hdr_am w = ARun tt (tab_hw w).
Proof.
  intros w. unfold hdr_am, tab_hw.
  cbv beta iota zeta delta [abind BITS gr us ur DROPBITS wset_s wset_r w_s w_r w_c]. reflexivity.
Qed.
Lemma mono_hdr : mono hdr_am.
Proof.
  unfold hdr_am.
  repeat (apply mono_bind; [first [apply mono_BITS | apply mono_us | apply mono_DROPBITS] | intros ?]).
  apply mono_DROPBITS.
Qed.
Lemma xrel_tab_hw : forall e w w2, xrel e w w2 -> xrel e (tab_hw w) (tab_hw w2).
Proof.
  intros e w w2 X. destruct (mono_hdr e w w2 tt (tab_hw w) X (hdr_am_run w)) as (w2' & E & X').
  rewrite hdr_am_run in E. injection E as <-. exact X'.
Qed.
Lemma xrel_tab_h0 : forall e w w2, xrel e w w2 -> xrel e (tab_h0 w) (tab_h0 w2).
Proof.
  intros e w w2 X. destruct (mono_us (fun s => iset_have s 0) e w w2 tt (tab_h0 w) X eq_refl) as (w2' & E & X').
  injection E as <-. exact X'.
Qed.

Definition ll1_am : AM unit :=
  do b <- BITS 3 ; do s <- gs (fun s => s) ; set_lens (arr_get order_a (is_have s)) b ;;
  us (fun s => iset_have s (wrap32 (is_have s + 1))) ;; DROPBITS 3.
Lemma ll1_am_run : forall w, ll1_am w = ARun tt (ll1_w w).
Proof.
  intros w. unfold ll1_am, ll1_w.
  cbv beta iota zeta delta [abind BITS gr gs set_lens us ur DROPBITS wset_s wset_r w_s w_r w_c]. reflexivity.
Qed.
Lemma mono_ll1 : mono ll1_am.
Proof.
  unfold ll1_am. apply mono_bind; [apply mono_BITS | intros b].
  apply mono_bind; [apply mono_gs | intros s].
  apply mono_bind; [apply mono_us | intros _].
  apply mono_bind; [apply mono_us | intros _]. apply mono_DROPBITS.
Qed.
Lemma xrel_ll1_w : forall e w w2, xrel e w w2 -> xrel e (ll1_w w) (ll1_w w2).
Proof.
  intros e w w2 X. destruct (mono_ll1 e w w2 tt (ll1_w w) X (ll1_am_run w)) as (w2' & E & X').
  rewrite ll1_am_run in E. injection E as <-. exact X'.
Qed.

(** NEEDBITS(3) leaves only with no input and fewer than 3 bits, taking nothing *)
Lemma needbits3_leave_inv : forall w w1, 0 <= ir_bits (w_r w) -> NEEDBITS 3 w = ALeave w1 ->
  w1 = w /\ ir_have (w_r w) = 0 /\ ir_bits (w_r w) < 3.
Proof.
  intros w w1 Hb HN.
  destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
  - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
    + rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. injection HN as <-. auto.
    + rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. discriminate HN.
  - rewrite (tb_needbits3_noop w B) in HN. discriminate HN.
Qed.

(** the replay of the order loop: the trips that completed on w complete on w2 (more input behind), and the rerun
    reaches the trip that left, with the same fuel *)
Lemma ll1_replay : forall (k : nat) (e : list Z) (w w1 w2 : iw),
  lenlens_while1 k w = ALeave w1 -> xrel e w w2 -> 0 <= ir_bits (w_r w) ->
  exists (k' : nat) (w1' : iw), lenlens_while1 k w2 = lenlens_while1 k' w1' /\ xrel e w1 w1'
    /\ lenlens_while1 k' w1 = ALeave w1 /\ ir_have (w_r w1) = 0 /\ 0 <= ir_bits (w_r w1) < 3
    /\ (is_have (w_s w1) <? is_ncode (w_s w1)) = true /\ (k' > 0)%nat.
Proof.
  induction k as [|k IH]; intros e w w1 w2 HL X Hb.
  { rewrite ll1_zero in HL. discriminate HL. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hh.
  2: { rewrite (ll1_exit0 k w Hh) in HL. discriminate HL. }
  destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
  - rewrite (ll1_trip0 k w w' Hh HN) in HL.
    destruct (mono_NEEDBITS 3 e w w2 tt w' X HN) as (w2' & HN2 & X').
    assert (Hb' : 3 <= ir_bits (w_r w')).
    { destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
      - assert (H1 : ir_have (w_r w) <> 0).
        { intro H0. rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN. }
        rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. injection HN as <-.
        unfold pull1. cbn [w_r wset_r ir_bits]. rewrite wrap32_id by lia. lia.
      - rewrite (tb_needbits3_noop w B) in HN. injection HN as <-. exact B. }
    assert (Hs2 : w_s w2 = w_s w) by (destruct X as (E & _); exact (erase_s _ _ E)).
    assert (Hh2 : (is_have (w_s w2) <? is_ncode (w_s w2)) = true) by (rewrite Hs2; exact Hh).
    rewrite (ll1_trip0 k w2 w2' Hh2 HN2).
    apply (IH e (ll1_w w') w1 (ll1_w w2') HL (xrel_ll1_w e w' w2' X')).
    unfold ll1_w. cbn [w_r ir_bits irset_bits]. rewrite wrap32_mod.
    pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)). lia.
  - destruct (needbits3_leave_inv w w' Hb HN) as (-> & H0 & B3).
    rewrite (ll1_leave0 k w w Hh HN) in HL. injection HL as <-.
    exists (S k), w2. split; [reflexivity|]. split; [exact X|].
    split; [exact (ll1_leave0 k w w Hh HN)|]. split; [exact H0|]. split; [lia|]. split; [exact Hh | lia].
  - exfalso. destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
    + destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      * rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
      * rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. discriminate HN.
    + rewrite (tb_needbits3_noop w B) in HN. discriminate HN.
Qed.
End TabM2.
