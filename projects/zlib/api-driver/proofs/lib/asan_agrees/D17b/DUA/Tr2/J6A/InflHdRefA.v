(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflHdRefA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (HNE-2,           ): HEAD's MODEL lemmas at ivar_ref, for J6A on gzio's code. gzio's zlib stores
   wbits := len (when wbits = 0) before the window-size check, which is the model's iv_16 = false branch (ivar_ref).
   The U line (J6U) stays at ivar_16, since its image is the set-16 zlib, which checks first.
   Copies, at ivar_ref:
   - of J6U/InflA_Head3a.InflA_Head1: head_Br (head_B in ivar_ref's order,        's J6P/InflA_Head3ap text),
     arm_HEAD_run_ref (       's proof), arm_HEAD_raw_ref, arm_HEAD_leave_ref;
   - of J6U/InflGzHd1: arm_HEAD_gz_ref, arm_HEAD_bad0_ref;
   - of J6U/InflHdHdM: harm_HEAD_raw_h_ref, _leave_h_ref, _gz_h_ref, _bad0_h_ref, _run_h_ref.
   hx, hx_eq, BITSv_mod and hd_gz are J6U's (they do not depend on the ivariant).
   zlib 1.4 (mmap-port           ): at 1.4 the model's ivar_ref HEAD checks the window size first, like iv_16, so
   head_Br and arm_HEAD_run_ref follow J6U's head_B / arm_HEAD_run (see head_Br's comment). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6 InflA_Head3 InflGzHd1 InflHdS InflHd2 InflHdHcrcM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflHdHdM.
Import InflA_Head3.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(** head_B at ivar_ref. zlib 1.4 (mmap-port           ; the model's InflateArms.arm_HEAD [14] branch, inflate.c
    l.548-554): at 1.4 every variant checks the window size first and stores len into wbits only when wbits = 0,
    after the check, so head_Br is J6U/InflA_Head3a.head_B's body (the 1.3.1 text stored first, then checked) and
    arm_HEAD_run_ref is InflA_Head3a.arm_HEAD_run's proof at ivar_ref. *)
Definition head_Br (w1 : iw) : ares unit :=
  let s := w_s w1 in let c := w_c w1 in let r := w_r w1 in
  let hd := ir_hold r in
  let hd2 := hd / 2 ^ 4 in
  let len := hd2 mod 2 ^ 4 + 8 in
  let r2 := irset_bits (irset_hold r hd2) (ir_bits r - 4) in
  if negb (hx hd mod 31 =? 0) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r)
  else if negb (hd mod 2 ^ 4 =? 8) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_unknown_compression_method) r)
  else if (15 <? len) || (negb (is_wbits s =? 0) && (is_wbits s <? len)) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size) r2)
  else ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land hd2 512 =? 0) then DICTID else TYPE))
                    (icset_adler c 1) (irset_bits (irset_hold r2 0) 0)).

Lemma arm_HEAD_run_ref : forall s c r s1 c1 r1,
  (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s1 c1 r1) -> s1 = s ->
  4 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_HEAD ivar_ref (mkW s c r) = head_Br (mkW s1 c1 r1).
Proof.
  intros s c r s1 c1 r1 Hw Hng HN -> Hb Hh.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64) by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
  unfold arm_HEAD. mstep1 (@gs_eq inflate_state). replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
    by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  replace (Z.land (is_wrap s) 1 =? 0) with false by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity). cbn [negb andb orb].
  mstep1 BITS_eq. rewrite hx_eq by exact Hh64.
  unfold head_Br. cbn [w_s w_c w_r].
  destruct (hx (ir_hold r1) mod 31 =? 0); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  mstep1 BITS_eq. rewrite (BITSv_mod (ir_hold r1) 4) by lia. unfold Z_DEFLATED.
  destruct (ir_hold r1 mod 2 ^ 4 =? 8); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  mstep1 DROPBITS_eq. irnorm. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
  mstep1 BITS_eq. irnorm. rewrite (BITSv_mod (ir_hold r1 / 2 ^ 4) 4) by lia.
  cbn [iv_16 ivar_ref]. mstep1 (@gs_eq inflate_state).
  destruct (15 <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L; cbn [orb]; [rewrite go_bad_eq; reflexivity|].
  apply Z.ltb_ge in L.
  assert (Hdm : 0 <= 2 ^ ((ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia | apply (Z.pow_lt_mono_r 2); lia]).
  destruct (is_wbits s =? 0) eqn:W0; cbn [negb andb].
  - mstep1 us_eq. unfold aux. cbn [iv_aux ivar_ref]. mstep1 us_eq. mstep1 us_eq. mstep1 set_adler_check_eq. mstep1 HOLD_eq. mstep1 set_mode_eq.
    rewrite INITBITS_eq. irnorm. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
    rewrite wrap32_id by exact Hdm. reflexivity.
  - destruct (is_wbits s <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L2; [rewrite go_bad_eq; reflexivity|].
    mstep1 (@aret_eq unit). unfold aux. cbn [iv_aux ivar_ref]. mstep1 us_eq. mstep1 us_eq. mstep1 set_adler_check_eq. mstep1 HOLD_eq. mstep1 set_mode_eq.
    rewrite INITBITS_eq. irnorm. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
    rewrite wrap32_id by exact Hdm. reflexivity.
Qed.

Lemma arm_HEAD_raw_ref : forall s c r, is_wrap s = 0 -> arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode s TYPEDO) c r).
Proof. intros s c r Hw. unfold arm_HEAD. mstep1 (@gs_eq inflate_state). rewrite Hw. cbn [Z.eqb]. apply set_mode_eq. Qed.

Lemma arm_HEAD_leave_ref : forall s c r w1,
  0 < is_wrap s < 8 -> NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_HEAD ivar_ref (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw HN. unfold arm_HEAD. mstep1 (@gs_eq inflate_state). replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. reflexivity.
Qed.

Lemma arm_HEAD_gz_ref : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> ir_hold r1 = 35615 ->
  arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hw W2 HN Hh. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq. rewrite Hh.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (35615 =? 35615)) with true by (rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  unfold hd_gz. destruct (is_wbits s =? 0).
  - mstep1 us_eq. mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

Lemma arm_HEAD_bad0_ref : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 = 0 ->
  (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1).
Proof.
  intros s c r r1 Hw W1 Hng HN. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
    by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  mstep1 BITS_eq. rewrite W1. cbn [Z.eqb orb]. rewrite go_bad_eq. reflexivity.
Qed.

(** HEAD with a gz_header (J6U/InflHdHdM's Section M at ivar_ref) *)
Section MR.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Ltac hdh_leaf := cbn [hres_of]; unfold whd; cbn [w_s w_c w_r]; first [reflexivity | (destruct s; reflexivity)].
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_HEAD_raw_h_ref : is_wrap s = 0 ->
    harm_HEAD ivar_ref (mkW (iset_head s H) c r, g) = HRun tt (whd (mkW (iset_mode s TYPEDO) c r) H, g).
  Proof.
    intros Hw. unfold harm_HEAD, hbind, hgs, hlift. hdh_step. rewrite Hw. cbn [Z.eqb]. hdh_step.
    rewrite set_mode_eq. hdh_step. hdh_leaf.
  Qed.

  Lemma harm_HEAD_leave_h_ref : forall w1, 0 < is_wrap s < 8 -> NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_HEAD ivar_ref (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 Hw HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_HEAD, hbind, hgs, hlift. hdh_step.
    replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia). hdh_step.
    rewrite HN'. reflexivity.
  Qed.

  Lemma harm_HEAD_gz_h_ref : forall r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> ir_hold r1 = 35615 ->
    harm_HEAD ivar_ref (mkW (iset_head s H) c r, g)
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

  Lemma harm_HEAD_bad0_h_ref : forall r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 = 0 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    harm_HEAD ivar_ref (mkW (iset_head s H) c r, g)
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

  Lemma harm_HEAD_run_h_ref : forall r1,
    (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    4 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
    harm_HEAD ivar_ref (mkW (iset_head s H) c r, g) = hres_of (head_Br (mkW s c r1)) H (gzh_set_done g (-1)).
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
    unfold head_Br. cbn [w_s w_c w_r].
    destruct (hx (ir_hold r1) mod 31 =? 0); cbn [negb]; hdh_step; [| rewrite go_bad_eq; hdh_step; hdh_leaf].
    rewrite BITS_eq. hdh_step. rewrite (BITSv_mod (ir_hold r1) 4) by lia. unfold Z_DEFLATED.
    destruct (ir_hold r1 mod 2 ^ 4 =? 8); cbn [negb]; hdh_step; [| rewrite go_bad_eq; hdh_step; hdh_leaf].
    rewrite DROPBITS_eq. irnorm. hdh_step. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
    rewrite BITS_eq. irnorm. hdh_step. rewrite (BITSv_mod (ir_hold r1 / 2 ^ 4) 4) by lia.
    cbn [iv_16 ivar_ref]. hdh_step.
    (* zlib 1.4 (mmap-port           ): the [14] branch checks first; J6U/InflHdHdM.harm_HEAD_run_h's tail at ivar_ref *)
    destruct (15 <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L; cbn [orb]; hdh_step; [rewrite go_bad_eq; hdh_step; hdh_leaf|].
    apply Z.ltb_ge in L.
    assert (Hdm : 0 <= 2 ^ ((ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia | apply (Z.pow_lt_mono_r 2); lia]).
    destruct (is_wbits s =? 0) eqn:W0; cbn [negb andb]; hdh_step.
    - rewrite us_eq. hdh_step. unfold aux. cbn [iv_aux ivar_ref]. rewrite us_eq. hdh_step. rewrite us_eq. hdh_step.
      rewrite set_adler_check_eq. hdh_step. rewrite HOLD_eq. hdh_step. rewrite set_mode_eq. hdh_step.
      rewrite INITBITS_eq. irnorm. hdh_step. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
      rewrite wrap32_id by exact Hdm. hdh_leaf.
    - destruct (is_wbits s <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L2; hdh_step; [rewrite go_bad_eq; hdh_step; hdh_leaf|].
      unfold aux. cbn [iv_aux ivar_ref]. rewrite us_eq. hdh_step. rewrite us_eq. hdh_step.
      rewrite set_adler_check_eq. hdh_step. rewrite HOLD_eq. hdh_step. rewrite set_mode_eq. hdh_step.
      rewrite INITBITS_eq. irnorm. hdh_step. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
      rewrite wrap32_id by exact Hdm. hdh_leaf.
  Qed.
End MR.
