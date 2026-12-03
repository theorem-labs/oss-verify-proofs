(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), G1 (              ,           ): CHECK, part 4: the model. arm_CHECK after NEEDBITS(32), for
   every wrap (zlib and gzip) and flags (adler32 or crc32): arm_CHECK_go names the states it passes through (ck_s2 /
   ck_c2 the totals, ck_s3 / ck_c3 the check when it is updated, ck_r3 out := left) and ends in BAD or in LENGTH's
   arm. arm_CHECK_nw: wrap = 0 goes straight to LENGTH; arm_CHECK_leave: NEEDBITS's leave. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
Import ListNotations.
Local Open Scope Z_scope.

Definition ck_out (r1 : iregs) : Z := wrap32 (ir_out r1 - ir_left r1).
Definition ck_s2 (s : inflate_state) (r1 : iregs) : inflate_state := iset_total s (wrap64 (is_total s + ck_out r1)).
Definition ck_c2 (c : icall) (r1 : iregs) : icall := icset_total_out c (wrap64 (ic_total_out c + ck_out r1)).
Definition ck_upd (s : inflate_state) (r1 : iregs) : bool :=
  negb (Z.land (is_wrap s) 4 =? 0) && negb (ck_out r1 =? 0).
Definition ck_A (s : inflate_state) (c : icall) (r1 : iregs) : Z :=
  UPDATE_CHECK_bytes (ck_s2 s r1) (is_check s) (arr_slice (ic_outbuf c) (ir_put r1 - ck_out r1) (ck_out r1)).
Definition ck_s3 (s : inflate_state) (c : icall) (r1 : iregs) : inflate_state :=
  if ck_upd s r1 then iset_check (ck_s2 s r1) (ck_A s c r1) else ck_s2 s r1.
Definition ck_c3 (s : inflate_state) (c : icall) (r1 : iregs) : icall :=
  if ck_upd s r1 then icset_adler (ck_c2 c r1) (ck_A s c r1) else ck_c2 c r1.
Definition ck_v (s : inflate_state) (r1 : iregs) : Z :=
  if negb (is_flags s =? 0) then ir_hold r1 else ZSWAP32 (ir_hold r1).
Definition ck_bad (s : inflate_state) (c : icall) (r1 : iregs) : bool :=
  negb (Z.land (is_wrap s) 4 =? 0) && negb (ck_v s r1 =? is_check (ck_s3 s c r1)).
Definition ck_r3 (r1 : iregs) : iregs := irset_out r1 (ir_left r1).

Lemma arm_CHECK_nw : forall s c r, is_wrap s = 0 ->
  arm_CHECK (mkW s c r) = arm_LENGTH (mkW (iset_mode s LENGTH) c r).
Proof.
  intros s c r Hw. unfold arm_CHECK. mstep1 (@gs_eq inflate_state). rewrite Hw. cbn [Z.eqb negb].
  mstep1 (@aret_eq bool). mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_CHECK_leave : forall s c r w1, is_wrap s <> 0 -> NEEDBITS 32 (mkW s c r) = ALeave w1 ->
  arm_CHECK (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw HN. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hw). cbn [negb]. rewrite abind_run, abind_run, HN. reflexivity.
Qed.

Lemma arm_CHECK_go : forall s c r r1, is_wrap s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_CHECK (mkW s c r)
  = if ck_bad s c r1
    then ARun tt (mkW (iset_mode (ck_s3 s c r1) BAD) (icset_msg (ck_c3 s c r1) MSG_incorrect_data_check) (ck_r3 r1))
    else arm_LENGTH (mkW (iset_mode (ck_s3 s c r1) LENGTH) (ck_c3 s c r1) (irset_bits (irset_hold (ck_r3 r1) 0) 0)).
Proof.
  intros s c r r1 Hw HN. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hw). cbn [negb]. rewrite abind_run, abind_run, HN. cbv beta iota.
  mstep1 (@gr_eq iregs). mstep1 ur_eq. mstep1 uc_eq. mstep1 us_eq. mstep1 (@gs_eq inflate_state). irnorm.
  unfold ck_bad, ck_s3, ck_c3, ck_upd, ck_A, ck_s2, ck_c2, ck_out, ck_v, ck_r3.
  cbn [is_wrap is_check is_flags iset_total ic_outbuf icset_total_out ir_put ir_hold ir_left ir_out].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (wrap32 (ir_out r1 - ir_left r1) =? 0)) eqn:EU.
  - rewrite abind_run. cbv beta iota. cbn [w_c w_r ic_outbuf icset_total_out ir_put irset_out].
    mstep1 set_adler_check_eq. mstep1 ur_eq. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). irnorm.
    cbn [is_wrap is_check is_flags iset_total iset_check ir_hold irset_out ir_left ic_outbuf icset_total_out].
    match goal with |- context [if ?b then _ else _] => destruct b eqn:EB end.
    + mstep1 go_bad_eq. rewrite aret_eq. cbv iota. rewrite aret_eq. reflexivity.
    + mstep1 INITBITS_eq. rewrite aret_eq. cbv iota. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 ur_eq. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). irnorm.
    cbn [is_wrap is_check is_flags iset_total ir_hold irset_out ir_left].
    match goal with |- context [if ?b then _ else _] => destruct b eqn:EB end.
    + mstep1 go_bad_eq. rewrite aret_eq. cbv iota. rewrite aret_eq. reflexivity.
    + mstep1 INITBITS_eq. rewrite aret_eq. cbv iota. mstep1 set_mode_eq. reflexivity.
Qed.
