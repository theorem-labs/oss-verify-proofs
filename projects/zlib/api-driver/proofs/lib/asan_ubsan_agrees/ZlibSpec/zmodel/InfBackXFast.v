(** * spec/zmodel/InfBackXFast — BK_EXTRA: the window through LEN's fast path and the record steps (g-residue,
              ;        's        piece)

    InfBackXTrip's [PF] through the fast loop ([ifbk_x]) and [back_fast] ([back_fast_x]: the window keeps its 32 KiB
    and a byte at every index, [last] kept, a message only with mode BAD); the record steps ([put_byte],
    [stored_copy], [match_copy_trip]) keep the window's length and its bytes at every index. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvTbl InfBack InfBackFuelFastB
  InfBackXTrip.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------------ *)
(** ** one [inflate_fast_bk] call, and [back_fast] *)
(* ------------------------------------------------------------------------ *)

Lemma ifbk_x : forall N S C R, arr_len (ic_outbuf C) = N -> WB (ic_outbuf C) ->
  let w1 := inflate_fast_bk (mkW S C R) in
  arr_len (ic_outbuf (w_c w1)) = N /\ WB (ic_outbuf (w_c w1)) /\ is_last (w_s w1) = is_last S
  /\ (ic_msg (w_c w1) = ic_msg C \/ is_mode (w_s w1) = BAD).
Proof.
  intros N S C R HL HW. cbv zeta. unfold inflate_fast_bk. cbv zeta. cbn [w_s w_c w_r].
  match goal with |- context [iterZ ?n ?st ?df ?f0] =>
    pose proof (iterZ_inv (PF N)
                  (fun p : ffs * option (Z * option Z) =>
                     PF N (fst p) /\ (forall md g, snd p = Some (md, Some g) -> md = BAD)) n st df f0) as IT;
    destruct (iterZ n st df f0) as [f mm] eqn:EI
  end.
  cbn [fst snd] in IT.
  destruct IT as [PFf MM].
  { unfold PF. cbn [f_ob]. split; [exact HL | exact HW]. }
  { intros a Ha. cbv beta.
    match goal with |- context [fast_trip_bk ?xx ?ss a] =>
      pose proof (PS_trip N xx ss a Ha) as P1; pose proof (MS_trip xx ss a) as M1;
      destruct (fast_trip_bk xx ss a) as [f'|f' m g] end.
    - unfold PS in P1. cbn [ffs_of] in P1. destruct (_ && _); cbn [fst snd]; [exact P1|].
      split; [exact P1 | intros md g E; discriminate E].
    - unfold PS in P1. cbn [ffs_of] in P1. cbn [MS] in M1. cbn [fst snd]. split; [exact P1|].
      intros md g' E. injection E as E1 E2. subst. destruct M1 as [X|X]; [discriminate X | exact X]. }
  { intros a Ha. cbn [fst snd]. split; [exact Ha | intros md g E; discriminate E]. }
  destruct PFf as [L1 W1].
  destruct mm as [[md [g|]]|]; cbn [w_s w_c w_r ic_outbuf ic_msg icset_msg icset_avail_out icset_avail_in icset_next_out
                                    icset_next_in icset_outbuf is_last iset_mode iset_bits iset_hold is_mode].
  all: cbn [f_ob fset_hold fset_bits fset_in].
  - split; [exact L1|]. split; [exact W1|]. split; [reflexivity|]. right. exact (MM md g eq_refl).
  - split; [exact L1|]. split; [exact W1|]. split; [reflexivity|]. left; reflexivity.
  - split; [exact L1|]. split; [exact W1|]. split; [reflexivity|]. left; reflexivity.
Qed.

Lemma back_fast_x : forall w, arr_len (is_window (w_s w)) = 32768 -> WB (is_window (w_s w)) ->
  let w' := back_fast w in
  arr_len (is_window (w_s w')) = 32768 /\ WB (is_window (w_s w')) /\ is_last (w_s w') = is_last (w_s w)
  /\ (ic_msg (w_c w') = ic_msg (w_c w) \/ is_mode (w_s w') = BAD).
Proof.
  intros [s c r] HL HW. cbv zeta. cbn [w_s w_c] in HL, HW |- *.
  rewrite InfBackFuelFastB.back_fast_split.
  set (S := w_s (InfBackFuelFastB.bf_restore (mkW s c r))).
  set (C := w_c (InfBackFuelFastB.bf_restore (mkW s c r))).
  set (R := w_r (InfBackFuelFastB.bf_restore (mkW s c r))).
  change (InfBackFuelFastB.bf_restore (mkW s c r)) with (mkW S C R).
  (* zlib 1.4 (            ,           ): bf_restore has no whave case any more *)
  assert (EO : ic_outbuf C = is_window s) by (unfold C, InfBackFuelFastB.bf_restore; cbn; reflexivity).
  assert (EL : is_last S = is_last s) by (unfold S, InfBackFuelFastB.bf_restore; cbn; reflexivity).
  assert (EM : ic_msg C = ic_msg c) by (unfold C, InfBackFuelFastB.bf_restore; cbn; reflexivity).
  clearbody S C R.
  pose proof (ifbk_x 32768 S C R ltac:(rewrite EO; exact HL) ltac:(rewrite EO; exact HW)) as IF. cbv zeta in IF.
  destruct (inflate_fast_bk (mkW S C R)) as [s1 c1 r1]. cbn [w_s w_c w_r] in IF.
  destruct IF as (I1 & I2 & I3 & I4).
  unfold InfBackFuelFastB.bf_load. cbn [w_s w_c w_r is_window iset_window is_last is_mode ic_msg].
  split; [exact I1|]. split; [exact I2|]. split; [rewrite I3; exact EL|].
  destruct I4 as [X|X]; [left; rewrite X; exact EM | right; exact X].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the record steps *)
(* ------------------------------------------------------------------------ *)

Lemma put_byte_x : forall w v, arr_len (is_window (w_s w)) = 32768 -> WB (is_window (w_s w)) ->
  arr_len (is_window (w_s (put_byte w v))) = 32768 /\ WB (is_window (w_s (put_byte w v))).
Proof.
  intros [s c r] v HL HW. unfold put_byte. cbn [w_s w_r is_window iset_window] in *.
  split; [rewrite arr_len_set; exact HL|]. apply WB_set; [exact HW|].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma copy_self_nat_x : forall n a from to, WB a -> WB (copy_self_nat a from to n) /\
  arr_len (copy_self_nat a from to n) = arr_len a.
Proof.
  induction n as [|n IH]; intros a from to H; cbn [copy_self_nat]; [split; [exact H | reflexivity]|].
  destruct (IH (arr_set a to (arr_get a from)) (from + 1) (to + 1) (WB_set a to _ H (H from))) as [W L].
  split; [exact W | rewrite L; apply arr_len_set].
Qed.

Lemma match_copy_trip_x : forall w, arr_len (is_window (w_s w)) = 32768 -> WB (is_window (w_s w)) ->
  arr_len (is_window (w_s (match_copy_trip w))) = 32768 /\ WB (is_window (w_s (match_copy_trip w))).
Proof.
  intros [s c r] HL HW. unfold match_copy_trip. cbn [w_s w_r] in *.
  destruct (_ <? ir_left r); cbn [is_window iset_window iset_length w_s].
  all: unfold copy_self;
       match goal with |- context [copy_self_nat ?a ?fr ?to ?n] =>
         destruct (copy_self_nat_x n a fr to HW) as [W L] end;
       cbn [is_window iset_length]; split; [rewrite L; exact HL | exact W].
Qed.

Lemma stored_copy_x : forall w, arr_len (is_window (w_s w)) = 32768 -> WB (is_window (w_s w)) ->
  0 <= ir_next (w_r w) ->
  (forall j, 0 <= j < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) j < 256) ->
  arr_len (is_window (w_s (stored_copy w))) = 32768 /\ WB (is_window (w_s (stored_copy w))).
Proof.
  intros [s c r] HL HW Hn HI. unfold stored_copy. cbn [w_s w_c w_r is_window iset_window iset_length] in *.
  split; [rewrite arr_len_blit; exact HL|].
  intros j. rewrite arr_get_blit.
  destruct ((ir_put r <=? j) && (j <? ir_put r + Z.max 0 (Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)))
            && arr_inb (is_window s) j) eqn:E; [| apply HW].
  apply andb_prop in E as [E _]. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  apply HI. lia.
Qed.

