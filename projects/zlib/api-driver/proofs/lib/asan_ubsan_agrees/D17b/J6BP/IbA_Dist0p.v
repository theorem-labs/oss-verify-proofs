(* E24b, IbA_Dist0 (          ): the model side of LEN's length / distance part, back_dist_am, stage by stage:
   the length's extra bits (back_extra_am), the distance code (two levels), the invalid code check, the offset's
   extra bits and the "too far back" check. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbLib6p IbPull6p IbA_LenSym0p.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma abind_run' : forall {A B} (m : AM A) (k : A -> AM B) w x w', m w = ARun x w' -> abind m k w = k x w'.
Proof. intros A B m k w x w' E. unfold abind. rewrite E. reflexivity. Qed.
Lemma abind_leave' : forall {A B} (m : AM A) (k : A -> AM B) w w', m w = ALeave w' -> abind m k w = ALeave w'.
Proof. intros A B m k w w' E. unfold abind. rewrite E. reflexivity. Qed.

(** ** back_extra_am *)
Definition addL (s : inflate_state) (v : Z) : inflate_state := iset_length s (is_length s + v).
Definition addO (s : inflate_state) (v : Z) : inflate_state := iset_offset s (is_offset s + v).
Definition bx_post (add : inflate_state -> Z -> inflate_state) (ex : Z) (w1 : iw) : iw :=
  lsym_drop ex (wset_s w1 (add (w_s w1) (BITSv (ir_hold (w_r w1)) ex))).

Lemma bx_zero : forall add w, is_extra (w_s w) = 0 -> back_extra_am add w = ARun tt w.
Proof. intros add w H. unfold back_extra_am, abind at 1, gs at 1. cbv beta iota. rewrite H. reflexivity. Qed.

Lemma bx_run : forall add w w1, is_extra (w_s w) <> 0 -> NEEDBITS (is_extra (w_s w)) w = ARun tt w1 ->
  back_extra_am add w = ARun tt (bx_post add (is_extra (w_s w)) w1).
Proof.
  intros add w w1 H E. unfold back_extra_am, abind at 1, gs at 1. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) H). cbv iota. unfold abind at 1. rewrite E. reflexivity.
Qed.

Lemma bx_leave : forall add w w1, is_extra (w_s w) <> 0 -> NEEDBITS (is_extra (w_s w)) w = ALeave w1 ->
  back_extra_am add w = ALeave w1.
Proof.
  intros add w w1 H E. unfold back_extra_am, abind at 1, gs at 1. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) H). cbv iota. unfold abind at 1. rewrite E. reflexivity.
Qed.

(** ** back_dist_am: the rest after the length's extra bits, and its tail after the distance symbol *)
Definition dist_check : AM bool :=
  do s <- gs (fun s => s) ;
  do left <- gr ir_left ;
  if is_wsize s - (if is_whave s <? is_wsize s then left else 0) <? is_offset s
  then go_bad MSG_invalid_distance_too_far_back ;; aret false
  else aret true.

Definition dist_tail (here : Z) : AM bool :=
  if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_distance_code ;; aret false
  else
    us (fun s => iset_offset s (code_val here)) ;;
    us (fun s => iset_extra s (Z.land (code_op here) 15)) ;;
    back_extra_am (fun s v => iset_offset s (is_offset s + v)) ;;
    dist_check.

Definition dist_rest : AM bool :=
  do s <- gs (fun s => s) ;
  do h1 <- DECODE1 (is_distcode s) (is_distbits s) ;
  do here <- (if Z.land (code_op h1) 240 =? 0
              then do h2 <- DECODE2 (is_distcode s) h1 ; DROPBITS (code_bits h1) ;; aret h2
              else aret h1) ;
  DROPBITS (code_bits here) ;;
  dist_tail here.

Lemma dist_A : forall op w,
  back_dist_am op w = abind (back_extra_am addL) (fun _ => dist_rest) (wset_s w (iset_extra (w_s w) (Z.land op 15))).
Proof. intros op w. reflexivity. Qed.

Lemma rest_leave1 : forall w w1,
  DECODE1 (is_distcode (w_s w)) (is_distbits (w_s w)) w = ALeave w1 -> dist_rest w = ALeave w1.
Proof.
  intros w w1 E1. unfold dist_rest, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. reflexivity.
Qed.

Lemma rest_term : forall w h1 w1,
  DECODE1 (is_distcode (w_s w)) (is_distbits (w_s w)) w = ARun h1 w1 -> Z.land (code_op h1) 240 <> 0 ->
  dist_rest w = dist_tail h1 (lsym_drop (code_bits h1) w1).
Proof.
  intros w h1 w1 E1 L. unfold dist_rest, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) L). reflexivity.
Qed.

Lemma rest_leave2 : forall w h1 w1 w2,
  DECODE1 (is_distcode (w_s w)) (is_distbits (w_s w)) w = ARun h1 w1 -> Z.land (code_op h1) 240 = 0 ->
  DECODE2 (is_distcode (w_s w)) h1 w1 = ALeave w2 -> dist_rest w = ALeave w2.
Proof.
  intros w h1 w1 w2 E1 L E2. unfold dist_rest, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. rewrite L. cbn [Z.eqb].
  unfold abind at 2. unfold abind at 1. rewrite E2. reflexivity.
Qed.

Lemma rest_link : forall w h1 w1 h2 w2,
  DECODE1 (is_distcode (w_s w)) (is_distbits (w_s w)) w = ARun h1 w1 -> Z.land (code_op h1) 240 = 0 ->
  DECODE2 (is_distcode (w_s w)) h1 w1 = ARun h2 w2 ->
  dist_rest w = dist_tail h2 (lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2)).
Proof.
  intros w h1 w1 h2 w2 E1 L E2. unfold dist_rest, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. rewrite L. cbn [Z.eqb].
  unfold abind at 2. unfold abind at 1. rewrite E2. reflexivity.
Qed.

Definition dt_badw (m : Z) (w : iw) : iw := wset_s (wset_c w (icset_msg (w_c w) m)) (iset_mode (w_s w) BAD).

Lemma tail_bad : forall here w, Z.land (code_op here) 64 <> 0 ->
  dist_tail here w = ARun false (dt_badw MSG_invalid_distance_code w).
Proof.
  intros here w H. unfold dist_tail. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.

Lemma tail_x : forall here w, Z.land (code_op here) 64 = 0 ->
  dist_tail here w = abind (back_extra_am addO) (fun _ => dist_check)
                       (wset_s w (iset_extra (iset_offset (w_s w) (code_val here)) (Z.land (code_op here) 15))).
Proof. intros here w H. unfold dist_tail. rewrite H. reflexivity. Qed.

Lemma check_ok : forall w,
  is_offset (w_s w) <= is_wsize (w_s w) - (if is_whave (w_s w) <? is_wsize (w_s w) then ir_left (w_r w) else 0) ->
  dist_check w = ARun true w.
Proof.
  intros w H. unfold dist_check. cbv beta iota delta [abind gs gr aret].
  rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

Lemma check_bad : forall w,
  is_wsize (w_s w) - (if is_whave (w_s w) <? is_wsize (w_s w) then ir_left (w_r w) else 0) < is_offset (w_s w) ->
  dist_check w = ARun false (dt_badw MSG_invalid_distance_too_far_back w).
Proof.
  intros w H. unfold dist_check. cbv beta iota delta [abind gs gr aret].
  rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.

(** ** len_k for a length symbol *)
Definition dist_trip : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit := bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip).
Definition dist_copy : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  bseq dist_trip (bwhile 259 (fun w => negb (is_length (w_s w) =? 0)) dist_trip).

Lemma len_k_dist : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here <> 0 -> Z.land (code_op here) 32 = 0 -> Z.land (code_op here) 64 = 0 ->
  len_k here b = match lift ZArmsGen.ib_in (back_dist_am (code_op here)) b with
                 | BOk _ true b1 => dist_copy b1
                 | BOk _ false b1 => BOk unit tt b1
                 | BOut _ b1 => BOut unit b1
                 end.
Proof.
  intros b here H0 H32 H64. unfold len_k. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H0), H32, H64. cbn [Z.eqb negb].
  unfold bbind. destruct (lift ZArmsGen.ib_in (back_dist_am (code_op here)) b) as [[|] b1 | b1]; reflexivity.
Qed.
