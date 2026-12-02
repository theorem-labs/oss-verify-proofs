(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart5 — layer 3: LENLENS restart (pc-inflate,           ; Z1's S2)

    LENLENS reads the code-length code lengths, three bits an item. Only the NEEDBITS 3 at an item's start can
    leave, before the item changes anything; the restart reads the item again. The zero fill and the CODES table
    build cannot leave, so the other leaves are in CODELENS, reached on the same trip ([RX_CODELENS]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvDec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCov.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvArms5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZCodeLens.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart4.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** One item of the first loop *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition blk1 : AM unit :=
  do b <- BITS 3 ;
  do s <- gs (fun s => s) ;
  set_lens (arr_get order_a (is_have s)) b ;;
  us (fun s => iset_have s (wrap32 (is_have s + 1))) ;;
  DROPBITS 3.

Definition st1 (w : iw) : iw := match blk1 w with ARun _ w' => w' | ALeave w' => w' | ARet _ w' => w' end.

Lemma blk1_run : forall w, blk1 w = ARun tt (st1 w).
Proof. intros w. reflexivity. Qed.

Lemma st1_s : forall w, w_s (st1 w) =
  iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (arr_get order_a (is_have (w_s w)))
    (wrap16 (BITSv (ir_hold (w_r w)) 3)))) (wrap32 (is_have (w_s w) + 1)).
Proof. intros w. reflexivity. Qed.
Lemma st1_c : forall w, w_c (st1 w) = w_c w. Proof. intros w. reflexivity. Qed.
Lemma st1_bits : forall w, ir_bits (w_r (st1 w)) = wrap32 (ir_bits (w_r w) - 3). Proof. intros w. reflexivity. Qed.
Lemma st1_hold : forall w, ir_hold (w_r (st1 w)) = Z.shiftr (ir_hold (w_r w)) 3. Proof. intros w. reflexivity. Qed.

Lemma rest1_eq : forall k w,
  (do b <- BITS 3 ; do s <- gs (fun s => s) ; set_lens (arr_get order_a (is_have s)) b ;;
   us (fun s => iset_have s (wrap32 (is_have s + 1))) ;; DROPBITS 3 ;; lenlens_while1 k) w = lenlens_while1 k (st1 w).
Proof. intros k w. reflexivity. Qed.

Lemma while1_eq : forall k w, is_have (w_s w) < is_ncode (w_s w) ->
  lenlens_while1 (S k) w = match NEEDBITS 3 w with
                           | ARun _ w1 => lenlens_while1 k (st1 w1)
                           | ALeave w1 => ALeave w1
                           | ARet rc w1 => ARet rc w1
                           end.
Proof.
  intros k w H. cbn [lenlens_while1]. rewrite gs_bind. cbv beta.
  apply Z.ltb_lt in H. rewrite H. cbv iota. rewrite abind_run.
  destruct (NEEDBITS 3 w) as [[] w1 | w1 | rc w1]; [| reflexivity | reflexivity].
  cbv beta. apply rest1_eq.
Qed.

Lemma while1_done : forall k w, is_ncode (w_s w) <= is_have (w_s w) -> lenlens_while1 k w = ARun tt w.
Proof.
  intros k w H. destruct k as [|k]; [reflexivity|].
  cbn [lenlens_while1]. rewrite gs_bind. cbv beta.
  replace (is_have (w_s w) <? is_ncode (w_s w)) with false by (symmetry; apply Z.ltb_ge; exact H).
  reflexivity.
Qed.

Lemma st1_frame : forall w, 0 <= is_have (w_s w) < 19 ->
  is_mode (w_s (st1 w)) = is_mode (w_s w) /\ is_nlen (w_s (st1 w)) = is_nlen (w_s w)
  /\ is_ndist (w_s (st1 w)) = is_ndist (w_s w) /\ is_ncode (w_s (st1 w)) = is_ncode (w_s w)
  /\ is_codes (w_s (st1 w)) = is_codes (w_s w) /\ is_work (w_s (st1 w)) = is_work (w_s w)
  /\ is_have (w_s (st1 w)) = is_have (w_s w) + 1 /\ arr_len (is_lens (w_s (st1 w))) = arr_len (is_lens (w_s w)).
Proof.
  intros w H. rewrite st1_s.
  cbn [is_mode is_nlen is_ndist is_ncode is_codes is_work is_have is_lens iset_have iset_lens].
  rewrite ?wrap32_id by lia. rewrite arr_len_set. repeat split.
Qed.

Lemma lens_set_order : forall lens h v, 0 <= h < 19 -> arr_len lens = 320 -> 0 <= v <= 7 ->
  (forall i, 0 <= i < h -> 0 <= arr_get lens (arr_get order_a i) <= 7) ->
  forall i, 0 <= i < h + 1 -> 0 <= arr_get (arr_set lens (arr_get order_a h) (wrap16 v)) (arr_get order_a i) <= 7.
Proof.
  intros lens h v Hh AL Hv QL i Hi. pose proof (order_range h Hh) as OR.
  rewrite arr_get_set. unfold arr_inb. rewrite AL.
  destruct (Z.eqb_spec (arr_get order_a h) (arr_get order_a i)).
  - replace ((0 <=? arr_get order_a h) && (arr_get order_a h <? 320)) with true
      by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    cbn [andb]. rewrite wrap16_id by lia. lia.
  - cbn [andb]. destruct (Z.eq_dec i h); [subst; congruence|]. apply QL. lia.
Qed.

Lemma More_st1 : forall dI dO w W, More dI dO w W -> More dI dO (st1 w) (st1 W).
Proof.
  intros dI dO w W M. assert (MB : MonoA blk1) by (unfold blk1, set_lens; monoa).
  destruct (MB dI dO w W M) as (R & _ & _). destruct (R tt (st1 w) (blk1_run w)) as (W' & EW & M').
  rewrite blk1_run in EW. injection EW as <-. exact M'.
Qed.

(** ** The first loop: fuel, restart, and what a finished loop gives *)

Lemma while1_fuel : forall k k' w, 0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 ->
  is_ncode (w_s w) - is_have (w_s w) <= Z.of_nat k -> is_ncode (w_s w) - is_have (w_s w) <= Z.of_nat k' ->
  lenlens_while1 k w = lenlens_while1 k' w.
Proof.
  induction k as [|k IH]; intros k' w H0 H19 L L'.
  - cbn [Z.of_nat] in L. rewrite (while1_done k' w) by lia. reflexivity.
  - destruct (Z.lt_ge_cases (is_have (w_s w)) (is_ncode (w_s w))) as [Lt | Ge].
    + destruct k' as [|k']; [cbn [Z.of_nat] in L'; lia|].
      rewrite !(while1_eq _ w Lt). destruct (NEEDBITS 3 w) as [[] w1 | w1 | rc w1] eqn:NB; try reflexivity.
      destruct (needbits_frame 8 3 w tt w1 NB) as (S1 & _).
      apply IH; rewrite st1_s; cbn [is_have is_ncode iset_have iset_lens]; rewrite S1;
        try (rewrite ?wrap32_id by lia); rewrite Nat2Z.inj_succ in L, L'; lia.
    + rewrite (while1_done (S k) w Ge), (while1_done k' w Ge). reflexivity.
Qed.

Lemma while1_restart : forall k dI dO Ws W V', More dI dO Ws W -> 0 <= ir_bits (w_r Ws) -> 0 <= is_have (w_s Ws) ->
  is_ncode (w_s Ws) <= 19 -> is_ncode (w_s Ws) - is_have (w_s Ws) <= Z.of_nat k -> lenlens_while1 k Ws = ALeave V' ->
  is_mode (w_s V') = is_mode (w_s Ws) /\ 0 <= is_have (w_s V') /\ is_ncode (w_s V') = is_ncode (w_s Ws)
  /\ (forall k', is_ncode (w_s V') - is_have (w_s V') <= Z.of_nat k' ->
        lenlens_while1 k' (partner dI dO W V') = lenlens_while1 k W).
Proof.
  induction k as [|k IH]; intros dI dO Ws W V' M Hb H0 H19 L E.
  - cbn [lenlens_while1] in E. discriminate E.
  - pose proof (mo_s _ _ _ _ M) as Hs.
    destruct (Z.lt_ge_cases (is_have (w_s Ws)) (is_ncode (w_s Ws))) as [Lt | Ge].
    2: { rewrite (while1_done (S k) Ws Ge) in E. discriminate E. }
    assert (LtW : is_have (w_s W) < is_ncode (w_s W)) by (rewrite Hs; exact Lt).
    rewrite (while1_eq k Ws Lt) in E.
    destruct (NEEDBITS 3 Ws) as [[] Ws1 | Ws1 | rc Ws1] eqn:NB; cbv beta iota in E; [| | discriminate E].
    + (* the item ran: the leave is later in the loop *)
      destruct (needbits_frame 8 3 Ws tt Ws1 NB) as (S1 & C1 & _).
      destruct (MonoA_NEEDBITS 3 dI dO Ws W M) as (R1 & _ & _). destruct (R1 tt Ws1 NB) as (W1 & EW1 & M1).
      destruct (needbits_frame 8 3 W tt W1 EW1) as (SW1 & CW1 & _).
      destruct (st1_frame Ws1 ltac:(rewrite S1; lia)) as (F1 & _ & _ & F4 & _ & _ & F7 & _).
      assert (Hb2 : 0 <= ir_bits (w_r (st1 Ws1))) by (rewrite st1_bits; apply wrap32_nonneg).
      destruct (IH dI dO (st1 Ws1) (st1 W1) V' (More_st1 dI dO Ws1 W1 M1) Hb2 ltac:(rewrite F7, S1; lia)
                  ltac:(rewrite F4, S1; exact H19) ltac:(rewrite F4, F7, S1; rewrite Nat2Z.inj_succ in L; lia) E)
        as (Hm' & H0' & Hn' & H').
      split; [rewrite Hm', F1, S1; reflexivity|]. split; [exact H0'|]. split; [rewrite Hn', F4, S1; reflexivity|].
      intros k' L'. rewrite (partner_icall dI dO W (st1 W1) V' ltac:(rewrite st1_c, CW1; reflexivity)), (H' k' L').
      rewrite (while1_eq k W LtW), EW1. reflexivity.
    + (* the NEEDBITS 3 left: the restart reads the item again *)
      injection E as <-.
      destruct (nb_leave8 3 Ws Ws1 NB Hb ltac:(lia)) as (Sv & Cv).
      split; [rewrite Sv; reflexivity|]. split; [rewrite Sv; exact H0|]. split; [rewrite Sv; reflexivity|].
      intros k' L'. destruct k' as [|k1].
      { exfalso. rewrite Sv in L'. cbn [Z.of_nat] in L'. lia. }
      assert (LtP : is_have (w_s (partner dI dO W Ws1)) < is_ncode (w_s (partner dI dO W Ws1)))
        by (change (w_s (partner dI dO W Ws1)) with (w_s Ws1); rewrite Sv; exact Lt).
      rewrite (while1_eq k1 _ LtP), (while1_eq k W LtW).
      rewrite (nb_restart 3 dI dO Ws W Ws1 M NB Hb ltac:(lia)).
      destruct (NEEDBITS 3 W) as [[] W1 | W1 | rc W1] eqn:EW1; try reflexivity.
      destruct (needbits_frame 8 3 W tt W1 EW1) as (SW1 & _).
      rewrite Sv in L'. rewrite Nat2Z.inj_succ in L, L'.
      apply while1_fuel; rewrite st1_s; cbn [is_have is_ncode iset_have iset_lens]; rewrite SW1, Hs;
        try (rewrite ?wrap32_id by lia); lia.
Qed.

Definition LL (w : iw) : Prop :=
  0 <= ir_bits (w_r w) /\ 0 <= ir_hold (w_r w) /\ 0 <= is_have (w_s w) <= 19 /\ is_ncode (w_s w) <= 19
  /\ arr_len (is_lens (w_s w)) = 320
  /\ (forall i, 0 <= i < is_have (w_s w) -> 0 <= arr_get (is_lens (w_s w)) (arr_get order_a i) <= 7).

Definition LF (s s' : inflate_state) : Prop :=
  is_mode s' = is_mode s /\ is_nlen s' = is_nlen s /\ is_ndist s' = is_ndist s /\ is_ncode s' = is_ncode s
  /\ is_codes s' = is_codes s /\ is_work s' = is_work s.

Lemma LF_refl : forall s, LF s s. Proof. intros s. repeat split. Qed.
Lemma LF_trans : forall s1 s2 s3, LF s1 s2 -> LF s2 s3 -> LF s1 s3.
Proof.
  intros s1 s2 s3 (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
  unfold LF. rewrite B1, B2, B3, B4, B5, B6. repeat split; assumption.
Qed.

Lemma LL_st1 : forall w1, LL w1 -> is_have (w_s w1) < is_ncode (w_s w1) -> LL (st1 w1) /\ LF (w_s w1) (w_s (st1 w1)).
Proof.
  intros w1 (Hb & Hh & Hv & Hn & AL & QL) Lt.
  destruct (st1_frame w1 ltac:(lia)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  split; [| unfold LF; repeat split; assumption].
  split; [rewrite st1_bits; apply wrap32_nonneg|]. split; [rewrite st1_hold; apply Z.shiftr_nonneg; exact Hh|].
  split; [lia|]. split; [lia|]. split; [lia|].
  rewrite F7. rewrite st1_s. cbn [is_lens iset_have iset_lens].
  pose proof (BITSv_bound (ir_hold (w_r w1)) 3 ltac:(lia)) as B3. change (2 ^ 3) with 8 in B3.
  apply lens_set_order; [lia | exact AL | lia | exact QL].
Qed.

Lemma LL_nb : forall w w1, LL w -> NEEDBITS 3 w = ARun tt w1 -> LL w1 /\ w_s w1 = w_s w /\ w_c w1 = w_c w.
Proof.
  intros w w1 L NB. pose proof L as (Hb & Hh & R). destruct (needbits_frame 8 3 w tt w1 NB) as (S1 & C1 & _).
  destruct (KT_NEEDBITS_k 8 3 _ _ _ _ _ w tt w1 NB (TBH_self w Hb Hh)) as (B1 & H1 & _).
  split; [| split; assumption]. split; [exact B1|]. split; [exact H1|]. rewrite S1. exact R.
Qed.

Lemma while1_run : forall k w w', LL w -> lenlens_while1 k w = ARun tt w' ->
  LL w' /\ LF (w_s w) (w_s w') /\ w_c w' = w_c w.
Proof.
  induction k as [|k IH]; intros w w' L E.
  - cbn [lenlens_while1] in E. injection E as <-. split; [exact L|]. split; [apply LF_refl | reflexivity].
  - destruct (Z.lt_ge_cases (is_have (w_s w)) (is_ncode (w_s w))) as [Lt | Ge].
    + rewrite (while1_eq k w Lt) in E.
      destruct (NEEDBITS 3 w) as [[] w1 | w1 | rc w1] eqn:NB; cbv beta iota in E; try discriminate E.
      destruct (LL_nb w w1 L NB) as (L1 & S1 & C1).
      destruct (LL_st1 w1 L1 ltac:(rewrite S1; exact Lt)) as (L2 & F2).
      destruct (IH (st1 w1) w' L2 E) as (L3 & F3 & C3).
      split; [exact L3|]. split.
      * rewrite <- S1. exact (LF_trans _ _ _ F2 F3).
      * rewrite C3, st1_c, C1. reflexivity.
    + rewrite (while1_done (S k) w Ge) in E. injection E as <-. split; [exact L|]. split; [apply LF_refl | reflexivity].
Qed.

(** ** The zero fill: it cannot leave, and it fills the rest *)

Lemma NL_while2 : forall k, NoLeave (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2]; [apply NL_ret|].
  apply NL_bind; [apply NL_gs | intros s]. apply NL_if; [| apply NL_ret].
  unfold set_lens. apply NL_bind; [apply NL_us | intros _]. apply NL_bind; [apply NL_us | intros _]. exact IH.
Qed.

Lemma WC6_while1 : forall k, WC6k (lenlens_while1 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while1]; [apply WC6_of_WCk, WC_ret|].
  unfold set_lens. repeat (match goal with |- WC6k (lenlens_while1 _) => exact IH end || wc6_step).
Qed.

Lemma WC6_while2 : forall k, WC6k (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2]; [apply WC6_of_WCk, WC_ret|].
  unfold set_lens. repeat (match goal with |- WC6k (lenlens_while2 _) => exact IH end || wc6_step).
Qed.

Definition st2 (w : iw) : iw :=
  wset_s w (iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (arr_get order_a (is_have (w_s w))) (wrap16 0)))
    (wrap32 (is_have (w_s w) + 1))).

Lemma rest2_eq : forall k w,
  (set_lens (arr_get order_a (is_have (w_s w))) 0 ;; us (fun s => iset_have s (wrap32 (is_have s + 1))) ;;
   lenlens_while2 k) w = lenlens_while2 k (st2 w).
Proof. intros k w. reflexivity. Qed.

Lemma while2_run : forall k w, LL w -> 19 - is_have (w_s w) <= Z.of_nat k ->
  exists w', lenlens_while2 k w = ARun tt w' /\ LL w' /\ LF (w_s w) (w_s w') /\ is_have (w_s w') = 19
    /\ w_r w' = w_r w /\ w_c w' = w_c w.
Proof.
  induction k as [|k IH]; intros w L Hk; pose proof L as (Hb & Hh & Hv & Hn & AL & QL).
  - exists w. cbn [Z.of_nat] in Hk. split; [reflexivity|]. split; [exact L|]. split; [apply LF_refl|].
    split; [lia|]. split; reflexivity.
  - cbn [lenlens_while2]. rewrite gs_bind. cbv beta.
    destruct (Z.ltb_spec (is_have (w_s w)) 19) as [Lt | Ge]; cbv iota.
    + rewrite rest2_eq.
      assert (L2 : LL (st2 w)).
      { unfold st2. split; [exact Hb|]. split; [exact Hh|]. cbn [w_s wset_s is_have is_ncode is_lens iset_have iset_lens].
        rewrite ?wrap32_id by lia. split; [lia|]. split; [exact Hn|]. split; [rewrite arr_len_set; exact AL|].
        apply lens_set_order; [lia | exact AL | lia | exact QL]. }
      assert (F2 : LF (w_s w) (w_s (st2 w))) by (unfold LF; repeat split).
      assert (H2 : is_have (w_s (st2 w)) = is_have (w_s w) + 1)
        by (unfold st2; cbn [w_s wset_s is_have iset_have iset_lens]; try apply wrap32_id; lia).
      destruct (IH (st2 w) L2 ltac:(rewrite H2; rewrite Nat2Z.inj_succ in Hk; lia)) as (w' & E & L3 & F3 & H19 & R3 & C3).
      exists w'. split; [exact E|]. split; [exact L3|]. split; [exact (LF_trans _ _ _ F2 F3)|].
      split; [exact H19|]. split; [rewrite R3; reflexivity | rewrite C3; reflexivity].
    + exists w. split; [reflexivity|]. split; [exact L|]. split; [apply LF_refl|]. split; [lia|]. split; reflexivity.
Qed.

(** ** LENLENS *)

Definition PLL (w : iw) : Prop :=
  LL w /\ 257 <= is_nlen (w_s w) <= 286 /\ 1 <= is_ndist (w_s w) <= 30
  /\ arr_len (is_codes (w_s w)) = 1444 /\ arr_len (is_work (w_s w)) = 288.

Lemma RX_LENLENS : RXP LENLENS PLL (arm_LENLENS ivar_slow NF).
Proof.
  intros dI dO Ws W V' M (L & QN & QD & Ac & Aw) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  pose proof L as (Hb & Hh & Hv & Hn & AL & QL).
  assert (F19 : Z.of_nat 19 = 19) by reflexivity.
  unfold arm_LENLENS in E. apply bind_leave in E. destruct E as [EL | ([] & Ws1 & EW1 & E2)].
  - (* the leave is in the first loop *)
    destruct (while1_restart 19 dI dO Ws W V' M Hb ltac:(lia) Hn ltac:(rewrite F19; lia) EL) as (Hm' & Hv0 & Hn' & WR).
    rewrite (disp_at _ LENLENS) by (cbn [w_s partner]; rewrite Hm'; exact Hm).
    change (sel NF LENLENS) with (arm_LENLENS ivar_slow NF). unfold arm_LENLENS.
    rewrite (abind_run (lenlens_while1 19) _ (partner dI dO W V')), (abind_run (lenlens_while1 19) _ W).
    rewrite (WR 19%nat ltac:(rewrite F19; lia)). reflexivity.
  - (* the first loop ran; the zero fill runs; the leave is in CODELENS *)
    destruct (while1_run 19 Ws Ws1 L EW1) as (L1 & F1 & C1).
    cbv beta in E2. destruct (leave_noleave _ _ _ _ E2 ltac:(apply NL_while2)) as ([] & Ws2 & EW2 & E3).
    destruct (while2_run 19 Ws1 L1 ltac:(rewrite F19; destruct L1 as (_ & _ & ? & _); lia))
      as (w2 & EW2' & L2 & F2 & H19 & R2 & C2).
    rewrite EW2 in EW2'. injection EW2' as <-.
    pose proof L2 as (B2 & Hh2 & Hv2 & Hn2 & AL2 & QL2).
    destruct (LF_trans _ _ _ F1 F2) as (_ & FN & FD & _ & FC & FW).
    assert (Acodes : arr_len (is_codes (w_s Ws2)) = 1444) by (rewrite FC; exact Ac).
    assert (Awork : arr_len (is_work (w_s Ws2)) = 288) by (rewrite FW; exact Aw).
    assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get (is_lens (w_s Ws2)) (0 + s) <= 7).
    { intros s Hs'. rewrite Z.add_0_l. destruct (order_cover s Hs') as (i & Hi & <-). apply QL2. lia. }
    pose proof (inflate_table_lengths CODES (is_lens (w_s Ws2)) 0 19 (is_codes (w_s Ws2)) 0 7 (is_work (w_s Ws2)))
      as LEN1. cbv zeta in LEN1.
    pose proof (tab_ok_of_shape CODES (is_lens (w_s Ws2)) 0 19 (is_codes (w_s Ws2)) 0 7 (is_work (w_s Ws2)) ltac:(lia)
                  ltac:(intros s Hs'; pose proof (L7 s Hs'); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs'; pose proof (L7 s Hs'); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as TS1.
    pose proof (rep_ok_of_shape CODES (is_lens (w_s Ws2)) 0 19 (is_codes (w_s Ws2)) 0 7 (is_work (w_s Ws2)) ltac:(lia)
                  ltac:(intros s Hs'; pose proof (L7 s Hs'); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs'; pose proof (L7 s Hs'); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as RS1.
    cbv beta in E3. rewrite gs_bind in E3. cbv beta in E3.
    destruct (inflate_table CODES (is_lens (w_s Ws2)) 0 19 (is_codes (w_s Ws2)) 0 7 (is_work (w_s Ws2)))
      as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, TS1, RS1. cbv iota in E3.
    destruct (leave_noleave _ _ _ _ E3 ltac:(noleave)) as ([] & Ws3 & Eu1 & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws4 & Er1 & E5).
    cbv beta in E5. destruct (negb (ret1 =? 0)) eqn:R1; cbv iota in E5.
    { exfalso. eapply NL_use; [| exact E5]. noleave. }
    destruct (leave_noleave _ _ _ _ E5 ltac:(noleave)) as ([] & Ws5 & Eu2 & E6).
    cbv beta in E6.
    unfold arm_LENLENS.
    apply (RXP_peel (lenlens_while1 19) _ dI dO Ws W V' tt Ws1);
      [apply MonoA_lenlens_while1 | apply WC6_while1 | exact M | exact EW1 | intros W1 M1].
    cbv beta. apply (RXP_peel (lenlens_while2 19) _ dI dO Ws1 W1 V' tt Ws2);
      [apply MonoA_lenlens_while2 | apply WC6_while2 | exact M1 | exact EW2 | intros W2 M2].
    cbv beta. apply (RXP_peel (gs (fun s => s)) _ dI dO Ws2 W2 V' (w_s Ws2) Ws2);
      [monoa | wc6 | exact M2 | reflexivity | intros W3 M3].
    cbv beta. rewrite IT1. cbv iota.
    apply (RXP_peel _ _ dI dO Ws2 W3 V' tt Ws3); [monoa | wc6 | exact M3 | exact Eu1 | intros W4 M4].
    cbv beta. apply (RXP_peel _ _ dI dO Ws3 W4 V' tt Ws4); [monoa | wc6 | exact M4 | exact Er1 | intros W5 M5].
    cbv beta. rewrite R1. cbv iota.
    apply (RXP_peel _ _ dI dO Ws4 W5 V' tt Ws5); [monoa | wc6 | exact M5 | exact Eu2 | intros W6 M6].
    cbv beta. apply (RXP_last CODELENS PCA (arm_CODELENS ivar_slow NF) dI dO Ws5 W6 V' RX_CODELENS M6); [| exact E6].
    (* PCA at the CODELENS entry *)
    rewrite negb_false_iff, Z.eqb_eq in R1.
    destruct (TS1 R1) as (TC1 & _). specialize (RS1 R1). destruct LEN1 as (LT1 & LW1).
    pose proof Eu1 as Q1. unfold us in Q1. injection Q1 as Q1.
    pose proof Er1 as Q2. unfold ur in Q2. injection Q2 as Q2.
    pose proof Eu2 as Q3. unfold us in Q3. injection Q3 as Q3.
    assert (P5 : is_codes (w_s Ws5) = tbl1 /\ is_lencode (w_s Ws5) = CDyn 0 /\ is_lenbits (w_s Ws5) = lb1
                 /\ is_work (w_s Ws5) = work1 /\ is_have (w_s Ws5) = 0 /\ is_nlen (w_s Ws5) = is_nlen (w_s Ws2)
                 /\ is_ndist (w_s Ws5) = is_ndist (w_s Ws2) /\ is_lens (w_s Ws5) = is_lens (w_s Ws2)
                 /\ ir_bits (w_r Ws5) = ir_bits (w_r Ws2) /\ ir_hold (w_r Ws5) = ir_hold (w_r Ws2))
      by (subst; repeat split).
    destruct P5 as (P5a & P5b & P5c & P5d & P5e & P5f & P5g & P5h & P5i & P5j).
    unfold PCA, PCB, CLI. cbn [w_s w_r wset_s].
    cbn [is_codes is_lencode is_lenbits is_work is_have is_nlen is_ndist is_lens iset_mode].
    rewrite P5a, P5b, P5c, P5d, P5e, P5f, P5g, P5h, P5i, P5j.
    split; [split; [exact B2 | split; [exact Hh2 | split; [reflexivity | split; [exists (next1 - 0); exact TC1 | exact RS1]]]] |].
    split; [split; [lia | split; [lia | split; [lia | split; [exact AL2 | intros i Hi; lia]]]] |].
    split; lia.
Qed.

(** ** TABLE: its NEEDBITS 14 leaves before anything changes; past it, the trip runs into LENLENS *)

Definition PT (w : iw) : Prop :=
  0 <= ir_bits (w_r w) /\ 0 <= ir_hold (w_r w) /\ arr_len (is_lens (w_s w)) = 320
  /\ arr_len (is_codes (w_s w)) = 1444 /\ arr_len (is_work (w_s w)) = 288.

Lemma RX_TABLE : RXP TABLE PT (arm_TABLE ivar_slow NF).
Proof.
  intros dI dO Ws W V' M (Hb & Hh & AL & Ac & Aw) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_TABLE in E. apply bind_leave in E. destruct E as [NB | ([] & Ws1 & ENB & E2)].
  - (* the NEEDBITS 14 left *)
    destruct (nb_leave8 14 Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ TABLE) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF TABLE) with (arm_TABLE ivar_slow NF). unfold arm_TABLE.
    apply bind_cong_l. exact (nb_restart 14 dI dO Ws W V' M NB Hb ltac:(lia)).
  - (* it ran: nothing leaves before LENLENS *)
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as (v1 & Ws2 & Eb1 & E3).
    destruct (leave_noleave _ _ _ _ E3 ltac:(noleave)) as ([] & Ws3 & Eu1 & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws4 & Ed1 & E5).
    destruct (leave_noleave _ _ _ _ E5 ltac:(noleave)) as (v2 & Ws5 & Eb2 & E6).
    destruct (leave_noleave _ _ _ _ E6 ltac:(noleave)) as ([] & Ws6 & Eu2 & E7).
    destruct (leave_noleave _ _ _ _ E7 ltac:(noleave)) as ([] & Ws7 & Ed2 & E8).
    destruct (leave_noleave _ _ _ _ E8 ltac:(noleave)) as (v3 & Ws8 & Eb3 & E9).
    destruct (leave_noleave _ _ _ _ E9 ltac:(noleave)) as ([] & Ws9 & Eu3 & E10).
    destruct (leave_noleave _ _ _ _ E10 ltac:(noleave)) as ([] & Ws10 & Ed3 & E11).
    destruct (leave_noleave _ _ _ _ E11 ltac:(noleave)) as (s11 & Ws11 & Eg & E12).
    cbv beta in E12. destruct ((286 <? is_nlen s11) || (30 <? is_ndist s11)) eqn:OR; cbv iota in E12.
    { exfalso. eapply NL_use; [| exact E12]. noleave. }
    destruct (leave_noleave _ _ _ _ E12 ltac:(noleave)) as ([] & Ws12 & Eu4 & E13).
    cbv beta in E13.
    unfold arm_TABLE.
    apply (RXP_peel (NEEDBITS 14) _ dI dO Ws W V' tt Ws1); [monoa | wc6 | exact M | exact ENB | intros W1 M1].
    cbv beta. apply (RXP_peel (BITS 5) _ dI dO Ws1 W1 V' v1 Ws2); [monoa | wc6 | exact M1 | exact Eb1 | intros W2 M2].
    cbv beta. apply (RXP_peel _ _ dI dO Ws2 W2 V' tt Ws3); [monoa | wc6 | exact M2 | exact Eu1 | intros W3 M3].
    cbv beta. apply (RXP_peel _ _ dI dO Ws3 W3 V' tt Ws4); [monoa | wc6 | exact M3 | exact Ed1 | intros W4 M4].
    cbv beta. apply (RXP_peel (BITS 5) _ dI dO Ws4 W4 V' v2 Ws5); [monoa | wc6 | exact M4 | exact Eb2 | intros W5 M5].
    cbv beta. apply (RXP_peel _ _ dI dO Ws5 W5 V' tt Ws6); [monoa | wc6 | exact M5 | exact Eu2 | intros W6 M6].
    cbv beta. apply (RXP_peel _ _ dI dO Ws6 W6 V' tt Ws7); [monoa | wc6 | exact M6 | exact Ed2 | intros W7 M7].
    cbv beta. apply (RXP_peel (BITS 4) _ dI dO Ws7 W7 V' v3 Ws8); [monoa | wc6 | exact M7 | exact Eb3 | intros W8 M8].
    cbv beta. apply (RXP_peel _ _ dI dO Ws8 W8 V' tt Ws9); [monoa | wc6 | exact M8 | exact Eu3 | intros W9 M9].
    cbv beta. apply (RXP_peel _ _ dI dO Ws9 W9 V' tt Ws10); [monoa | wc6 | exact M9 | exact Ed3 | intros W10 M10].
    cbv beta. apply (RXP_peel (gs (fun s => s)) _ dI dO Ws10 W10 V' s11 Ws11);
      [monoa | wc6 | exact M10 | exact Eg | intros W11 M11].
    cbv beta. rewrite OR. cbv iota.
    apply (RXP_peel _ _ dI dO Ws11 W11 V' tt Ws12); [monoa | wc6 | exact M11 | exact Eu4 | intros W12 M12].
    cbv beta. apply (RXP_last LENLENS PLL (arm_LENLENS ivar_slow NF) dI dO Ws12 W12 V' RX_LENLENS M12); [| exact E13].
    (* PLL at the LENLENS entry *)
    destruct (KT_NEEDBITS_k 8 14 _ _ _ _ _ Ws tt Ws1 ENB (TBH_self Ws Hb Hh)) as (B1 & H1 & _).
    destruct (needbits_frame 8 14 Ws tt Ws1 ENB) as (S1 & _).
    apply Bool.orb_false_elim in OR. destruct OR as [O1 O2]. apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
    pose proof Eb1 as Q1. unfold BITS, gr in Q1. injection Q1 as Q1a Q1b.
    pose proof Eu1 as Q2. unfold us in Q2. injection Q2 as Q2.
    pose proof Ed1 as Q3. unfold DROPBITS, ur in Q3. injection Q3 as Q3.
    pose proof Eb2 as Q4. unfold BITS, gr in Q4. injection Q4 as Q4a Q4b.
    pose proof Eu2 as Q5. unfold us in Q5. injection Q5 as Q5.
    pose proof Ed2 as Q6. unfold DROPBITS, ur in Q6. injection Q6 as Q6.
    pose proof Eb3 as Q7. unfold BITS, gr in Q7. injection Q7 as Q7a Q7b.
    pose proof Eu3 as Q8. unfold us in Q8. injection Q8 as Q8.
    pose proof Ed3 as Q9. unfold DROPBITS, ur in Q9. injection Q9 as Q9.
    pose proof Eg as Q10. unfold gs in Q10. injection Q10 as Q10a Q10b.
    pose proof Eu4 as Q11. unfold us in Q11. injection Q11 as Q11.
    assert (V1 : 0 <= v1 < 32).
    { rewrite <- Q1a. pose proof (BITSv_bound (ir_hold (w_r Ws1)) 5 ltac:(lia)) as BB. change (2 ^ 5) with 32 in BB. lia. }
    assert (V2 : 0 <= v2 < 32).
    { rewrite <- Q4a. pose proof (BITSv_bound (ir_hold (w_r Ws4)) 5 ltac:(lia)) as BB. change (2 ^ 5) with 32 in BB. lia. }
    assert (V3 : 0 <= v3 < 16).
    { rewrite <- Q7a. pose proof (BITSv_bound (ir_hold (w_r Ws7)) 4 ltac:(lia)) as BB. change (2 ^ 4) with 16 in BB. lia. }
    assert (P : is_nlen (w_s Ws12) = v1 + 257 /\ is_ndist (w_s Ws12) = v2 + 1 /\ is_ncode (w_s Ws12) = v3 + 4
                /\ is_have (w_s Ws12) = 0 /\ is_lens (w_s Ws12) = is_lens (w_s Ws1)
                /\ is_codes (w_s Ws12) = is_codes (w_s Ws1) /\ is_work (w_s Ws12) = is_work (w_s Ws1)
                /\ ir_bits (w_r Ws12) = wrap32 (ir_bits (w_r Ws7) - 4)
                /\ ir_hold (w_r Ws12) = Z.shiftr (Z.shiftr (Z.shiftr (ir_hold (w_r Ws1)) 5) 5) 4
                /\ is_nlen s11 = v1 + 257 /\ is_ndist s11 = v2 + 1)
      by (subst; repeat split).
    destruct P as (Pa & Pb & Pc & Pd & Pe & Pf & Pg & Ph & Pi & Pj & Pk).
    rewrite S1 in Pe, Pf, Pg.
    unfold PLL, LL. cbn [w_s w_r wset_s].
    cbn [is_nlen is_ndist is_ncode is_have is_lens is_codes is_work iset_mode].
    rewrite Pa, Pb, Pc, Pd, Pe, Pf, Pg, Ph, Pi.
    split; [| split; [lia | split; [lia | split; lia]]].
    split; [apply wrap32_nonneg|].
    split; [apply Z.shiftr_nonneg, Z.shiftr_nonneg, Z.shiftr_nonneg; exact H1|].
    split; [lia|]. split; [lia|]. split; [exact AL | intros i Hi; lia].
Qed.

End RtBudS.
