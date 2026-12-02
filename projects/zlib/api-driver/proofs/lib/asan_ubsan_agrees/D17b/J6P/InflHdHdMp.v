(*         P2-E13: J6U/InflHdHdM.v ported to the plain image by renames (                  ), then P's module path
   for InflA_Head1 (                  ). *)
(*           (E13 remainder,           's piece of                  ): HEAD with a gz_header, the model. harm_HEAD on
   the state with its head H <> 0 is arm_HEAD's result (E12's arm_HEAD_raw / _leave / _gz / _bad0 / _run) with the head
   kept; the header gets done := -1 (inflate.c:640-641) on every path past the gzip test, before the zlib checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Head3ap InflA_Head3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import InflA_Head3ap.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hdh_head_wbits : forall s h x, iset_wbits (iset_head s h) x = iset_head (iset_wbits s x) h. Proof. intros [] h x; reflexivity. Qed.
Lemma hdh_wbits_head : forall s h, is_wbits (iset_head s h) = is_wbits s. Proof. intros [] h; reflexivity. Qed.
Lemma hdh_wrap_head : forall s h, is_wrap (iset_head s h) = is_wrap s. Proof. intros [] h; reflexivity. Qed.

(** one round: beta / iota / zeta, the iw projections, the head-oblivious reads *)
Ltac hdh_step := cbv beta iota zeta; cbn [fst snd w_s w_c w_r];
  rewrite ?ih_head, ?ih_flags, ?ih_check, ?hdh_wbits_head, ?hdh_wrap_head; cbv beta iota zeta.
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  (** a leaf: hres_of / whd on the right, then the two states agree field by field *)
  Ltac hdh_leaf := cbn [hres_of]; unfold whd; cbn [w_s w_c w_r]; first [reflexivity | (destruct s; reflexivity)].
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_HEAD_raw_h : is_wrap s = 0 ->
    harm_HEAD ivar_16 (mkW (iset_head s H) c r, g) = HRun tt (whd (mkW (iset_mode s TYPEDO) c r) H, g).
  Proof.
    intros Hw. unfold harm_HEAD, hbind, hgs, hlift. hdh_step. rewrite Hw. cbn [Z.eqb]. hdh_step.
    rewrite set_mode_eq. hdh_step. hdh_leaf.
  Qed.

  Lemma harm_HEAD_leave_h : forall w1, 0 < is_wrap s < 8 -> NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_HEAD ivar_16 (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 Hw HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_HEAD, hbind, hgs, hlift. hdh_step.
    replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia). hdh_step.
    rewrite HN'. reflexivity.
  Qed.

  Lemma harm_HEAD_gz_h : forall r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> ir_hold r1 = 35615 ->
    harm_HEAD ivar_16 (mkW (iset_head s H) c r, g)
    = HRun tt (whd (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0)) H, g).
  Proof.
    intros r1 Hw W2 HN Hh. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_HEAD, hus, hbind, hgs, hret, hlift. hdh_step.
    replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia). hdh_step.
    rewrite HN'. hdh_step. rewrite HOLD_eq. hdh_step. rewrite Hh.
    replace (negb (Z.land (is_wrap s) 2 =? 0) && (35615 =? 35615)) with true by (rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
    hdh_step. unfold hd_gz. destruct (is_wbits s =? 0); hdh_step.
    - rewrite us_eq. hdh_step. rewrite us_eq. hdh_step. unfold CRC2. rewrite us_eq. hdh_step.
      rewrite INITBITS_eq. hdh_step. rewrite set_mode_eq. hdh_step. hdh_leaf.
    - rewrite us_eq. hdh_step. unfold CRC2. rewrite us_eq. hdh_step.
      rewrite INITBITS_eq. hdh_step. rewrite set_mode_eq. hdh_step. hdh_leaf.
  Qed.

  Lemma harm_HEAD_bad0_h : forall r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 = 0 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    harm_HEAD ivar_16 (mkW (iset_head s H) c r, g)
    = HRun tt (whd (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1) H, gzh_set_done g (-1)).
  Proof.
    intros r1 Hw W1 Hng HN. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_HEAD, hus, hbind, hgs, hret, hlift, head_upd. hdh_step.
    replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia). hdh_step.
    rewrite HN'. hdh_step. rewrite HOLD_eq. hdh_step.
    replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
      by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
    hdh_step. rewrite HB. hdh_step. rewrite BITS_eq. hdh_step. rewrite W1. cbn [Z.eqb orb]. hdh_step.
    rewrite go_bad_eq. hdh_step. hdh_leaf.
  Qed.

  Lemma harm_HEAD_run_h : forall r1,
    (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    4 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
    harm_HEAD ivar_16 (mkW (iset_head s H) c r, g) = hres_of (head_B (mkW s c r1)) H (gzh_set_done g (-1)).
  Proof.
    intros r1 Hw Hng HN Hb Hh.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64) by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_HEAD, hus, hbind, hgs, hret, hlift, head_upd. hdh_step.
    replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia). hdh_step.
    rewrite HN'. hdh_step. rewrite HOLD_eq. hdh_step.
    replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
      by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
    hdh_step. rewrite HB. hdh_step.
    replace (Z.land (is_wrap s) 1 =? 0) with false by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    rewrite BITS_eq. hdh_step. cbn [orb]. rewrite hx_eq by exact Hh64.
    unfold head_B. cbn [w_s w_c w_r].
    destruct (hx (ir_hold r1) mod 31 =? 0); cbn [negb]; hdh_step; [| rewrite go_bad_eq; hdh_step; hdh_leaf].
    rewrite BITS_eq. hdh_step. rewrite (BITSv_mod (ir_hold r1) 4) by lia. unfold Z_DEFLATED.
    destruct (ir_hold r1 mod 2 ^ 4 =? 8); cbn [negb]; hdh_step; [| rewrite go_bad_eq; hdh_step; hdh_leaf].
    rewrite DROPBITS_eq. irnorm. hdh_step. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
    rewrite BITS_eq. irnorm. hdh_step. rewrite (BITSv_mod (ir_hold r1 / 2 ^ 4) 4) by lia.
    cbn [iv_16 ivar_16]. hdh_step.
    destruct (15 <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L; cbn [orb]; hdh_step; [rewrite go_bad_eq; hdh_step; hdh_leaf|].
    apply Z.ltb_ge in L.
    assert (Hdm : 0 <= 2 ^ ((ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia | apply (Z.pow_lt_mono_r 2); lia]).
    destruct (is_wbits s =? 0) eqn:W0; cbn [negb andb]; hdh_step.
    - rewrite us_eq. hdh_step. unfold aux. cbn [iv_aux ivar_16]. rewrite us_eq. hdh_step. rewrite us_eq. hdh_step.
      rewrite set_adler_check_eq. hdh_step. rewrite HOLD_eq. hdh_step. rewrite set_mode_eq. hdh_step.
      rewrite INITBITS_eq. irnorm. hdh_step. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
      rewrite wrap32_id by exact Hdm. hdh_leaf.
    - destruct (is_wbits s <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L2; hdh_step; [rewrite go_bad_eq; hdh_step; hdh_leaf|].
      unfold aux. cbn [iv_aux ivar_16]. rewrite us_eq. hdh_step. rewrite us_eq. hdh_step.
      rewrite set_adler_check_eq. hdh_step. rewrite HOLD_eq. hdh_step. rewrite set_mode_eq. hdh_step.
      rewrite INITBITS_eq. irnorm. hdh_step. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
      rewrite wrap32_id by exact Hdm. hdh_leaf.
  Qed.
End M.
