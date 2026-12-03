(*         (ZIB_P, LEN group): the plain-image (P) twin of                 , on        's J6P out10 and P-IFW's              
   (                       IfBkRun -> IfBkRunp, If6_run -> If6_runp, J6U InffastCtx -> J6S's). *)
(*            (E24b, LEN's fast path, the model): one back_step at LEN with have >= 6 and left >= 258 is back_fast,
   and back_fast's inflate_fast_bk call in the form the machine's call is proved in (IfBkSpec): on the state whose
   scalars inflateBack's walk does not track are memory's (sfill), and on just the unread input (IbFastShift). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastCtx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require If6_runp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfBkNowin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IfBkRunp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the scalars inflate_fast's precondition wants in memory (J6S/ISLayout) that inflateBack's walk does not track;
    the fast call runs on a state with memory's values for them *)
Record isu : Type := ISU {
  u_wrap : Z; u_havedict : Z; u_flags : Z; u_dmax : Z; u_check : Z; u_total : Z; u_head : Z; u_wbits : Z;
  u_length : Z; u_offset : Z; u_extra : Z; u_ncode : Z; u_nlen : Z; u_ndist : Z; u_have : Z; u_back : Z; u_was : Z;
  (* zlib 1.4 (            ,           , s1's ask 2): reqwrap / reqbits are never written by 1.4's
     inflateBackInit_, so on an inflateBack state they are allocation bytes, like the fields above *)
  u_reqwrap : Z; u_reqbits : Z }.

Definition sfill (s : inflate_state) (u : isu) : inflate_state :=
  mkIS (is_mode s) (is_last s) (u_wrap u) (u_havedict u) (u_flags u) (u_dmax u) (u_check u) (u_total u)
       (u_head u) (u_wbits u) (is_wsize s) (is_whave s) (is_wnext s) (is_window s) (is_window_blk s)
       (is_hold s) (is_bits s) (u_length u) (u_offset u) (u_extra u) (is_lencode s) (is_distcode s)
       (is_lenbits s) (is_distbits s) (u_ncode u) (u_nlen u) (u_ndist u) (u_have u) (is_next s)
       (is_lens s) (is_work s) (is_codes s) (is_sane s) (u_back u) (u_was u) (is_self_blk s)
       (u_reqwrap u) (u_reqbits u).   (*                          zlib 1.4's two fields, memory's (s1's ask 2) *)

Lemma sfill_sagree : forall s u, sagree s (sfill s u).
Proof. intros s u. split; [reflexivity|]. split; [reflexivity|]. intros p i. reflexivity. Qed.

Lemma ff_loop_bk_sfill : forall s u c r, ff_loop_bk (sfill s u) c r = ff_loop_bk s c r.
Proof.
  intros s u c r. unfold ff_loop_bk.
  change (ffx_of (sfill s u) c r) with (ffx_of s c r). change (ff0_of (sfill s u) c) with (ff0_of s c).
  apply iterZ_ext. intros f. cbv beta.
  rewrite (fast_trip_bk_agree (ffx_of s c r) (ffx_of s c r) s (sfill s u)) by (apply sfill_sagree || (repeat split)).
  reflexivity.
Qed.

Lemma ff_ok_bk_sfill : forall s u c r, ff_ok_bk (sfill s u) c r = ff_ok_bk s c r.
Proof.
  intros s u c r. unfold ff_ok_bk, loop_ok_bk.
  change (ffx_of (sfill s u) c r) with (ffx_of s c r). change (ff0_of (sfill s u) c) with (ff0_of s c).
  apply iterZ_ext. intros f. cbv beta.
  rewrite (trip_ok_agree (ffx_of s c r) (ffx_of s c r) s (sfill s u)) by (apply sfill_sagree || (repeat split)).
  rewrite (fast_trip_bk_agree (ffx_of s c r) (ffx_of s c r) s (sfill s u)) by (apply sfill_sagree || (repeat split)).
  reflexivity.
Qed.

(* the call leaves the untracked scalars alone *)
Lemma inflate_fast_bk_sfill : forall s u c r,
  inflate_fast_bk (mkW (sfill s u) c r)
  = mkW (sfill (w_s (inflate_fast_bk (mkW s c r))) u) (w_c (inflate_fast_bk (mkW s c r))) (w_r (inflate_fast_bk (mkW s c r))).
Proof.
  intros s u c r. rewrite !inflate_fast_bk_eq, ff_loop_bk_sfill.
  destruct (ff_loop_bk s c r) as [f [[md [msg|]]|]]; reflexivity.
Qed.

(** back_fast's call, its pieces named *)
Definition lf_s (w : iw) : inflate_state :=
  (* zlib 1.4 (            ,           ): no whave update before inflate_fast any more (InfBack.back_fast) *)
  iset_bits (iset_hold (w_s w) (ir_hold (w_r w))) (ir_bits (w_r w)).
Definition lf_c (w : iw) : icall :=
  icset_avail_out (icset_next_out (icset_outbuf (icset_avail_in (icset_next_in (w_c w) (ir_next (w_r w)))
                                                                (ir_have (w_r w)))
                                                (is_window (lf_s w))) (ir_put (w_r w))) (ir_left (w_r w)).
Definition lf_r (w : iw) : iregs := irset_out (w_r w) (is_wsize (lf_s w)).
(* what back_fast keeps of the call's result *)
Definition lf_back (w' : iw) : iw :=
  let s' := w_s w' in let c' := w_c w' in
  mkW (iset_window s' (ic_outbuf c')) c'
      (irset_bits (irset_hold (irset_have (irset_next (irset_left (irset_put (w_r w') (ic_next_out c')) (ic_avail_out c'))
                                                      (ic_next_in c')) (ic_avail_in c'))
                              (is_hold s')) (is_bits s')).

Lemma back_fast_eq : forall w, back_fast w = lf_back (inflate_fast_bk (mkW (lf_s w) (lf_c w) (lf_r w))).
Proof. intros w. reflexivity. Qed.

(* the run on the unread input, with next_in moved back and the input put back (IbFastShift) *)
Definition lf_unshift (c : icall) (w' : iw) : iw :=
  mkW (w_s w') (icset_input (icset_next_in (w_c w') (ic_next_in (w_c w') + ic_next_in c)) (ic_input c)) (w_r w').

Lemma back_fast_normc : forall w,
  back_fast w = lf_back (lf_unshift (lf_c w) (inflate_fast_bk (mkW (lf_s w) (ib_normc (lf_c w)) (lf_r w)))).
Proof. intros w. rewrite back_fast_eq, inflate_fast_bk_normc. reflexivity. Qed.

(** one back_step at LEN, the fast path *)
Lemma back_step_len_fast : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = LEN -> 6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool true (bset_w b (back_fast (b_w b))).
Proof.
  intros b Hm Hh Hl. unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (LEN =? TYPE) with false. change (LEN =? STORED) with false. change (LEN =? TABLE) with false.
  change (LEN =? LEN) with true. cbv iota.
  unfold bseq, bbind at 1, back_LEN, bbind at 1, bgets at 1. cbv beta iota.
  rewrite (proj2 (Z.leb_le 6 _) Hh), (proj2 (Z.leb_le 258 _) Hl). cbv beta iota.
  unfold bmod, bret. reflexivity.
Qed.

(** the call's counts: avail_in / avail_out move with next_in / next_out *)
Local Ltac post_open :=
  cbv beta iota zeta delta [If6_runp.ff_post];
  match goal with |- context [match ?mm with Some _ => _ | None => _ end] =>
    destruct mm as [[? [?|]]|] end;
  cbn [w_c w_s w_r ic_avail_in ic_avail_out ic_next_in ic_next_out ic_msg icset_msg icset_avail_out icset_avail_in
       icset_next_out icset_next_in icset_outbuf].

Lemma inflate_fast_bk_avail_in : forall s c r, 5 <= ic_avail_in c < 2 ^ 32 + 5 ->
  ic_avail_in (w_c (inflate_fast_bk (mkW s c r)))
  = wrap32 (ic_next_in c + ic_avail_in c - ic_next_in (w_c (inflate_fast_bk (mkW s c r)))).
Proof.
  intros s c r Ha. rewrite inflate_fast_bk_eq. destruct (ff_loop_bk s c r) as [f mm]. post_open.
  all: unfold ffx_of; cbn [x_last]; rewrite (wrap32_id (ic_avail_in c - 5)) by lia.
  all: destruct (_ <? _); f_equal; lia.
Qed.

Lemma inflate_fast_bk_avail_out : forall s c r, 257 <= ic_avail_out c < 2 ^ 32 + 257 ->
  ic_avail_out (w_c (inflate_fast_bk (mkW s c r)))
  = wrap32 (ic_next_out c + ic_avail_out c - ic_next_out (w_c (inflate_fast_bk (mkW s c r)))).
Proof.
  intros s c r Ha. rewrite inflate_fast_bk_eq. destruct (ff_loop_bk s c r) as [f mm]. post_open.
  all: unfold ffx_of; cbn [x_end]; rewrite (wrap32_id (ic_avail_out c - 257)) by lia.
  all: destruct (_ <? _); f_equal; lia.
Qed.

(** the messages inflate_fast can set: the three inffast.c strings (the same addresses as infback.c's) *)
Definition fast_msg (g : Z) : Prop :=
  g = MSG_invalid_literal_length_code \/ g = MSG_invalid_distance_code \/ g = MSG_invalid_distance_too_far_back.

(* every condition left in the goal split; each end is a continue (no message) or a break with one of the three *)
Local Ltac msg_fin :=
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  let H := fresh "H" in intros H;
  first [ discriminate H
        | injection H as _ _ <-; unfold fast_msg;
          first [left; reflexivity | right; left; reflexivity | right; right; reflexivity] ].

Lemma dodist_bk_msg : forall k x s here f f' md g, dodist_bk k x s here f = FBreak f' md (Some g) -> fast_msg g.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dodist_bk_S in H. revert H. unfold dd_step, dd_len, dd_far. cbv beta zeta.
  destruct (negb (Z.land (code_op here) 16 =? 0)); [|destruct (Z.land (code_op here) 64 =? 0); [apply IH|]];
    msg_fin.
Qed.

Lemma dolen_bk_msg : forall k x s here f f' md g, dolen_bk k x s here f = FBreak f' md (Some g) -> fast_msg g.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dolen_bk_S in H. revert H. unfold dl_step. cbv beta zeta.
  destruct (code_op here =? 0); [msg_fin|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [unfold dl_len; cbv beta zeta; apply dodist_bk_msg|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH | msg_fin].
Qed.

Lemma fast_trip_bk_msg : forall x s f f' md g, fast_trip_bk x s f = FBreak f' md (Some g) -> fast_msg g.
Proof. intros x s f f' md g H. unfold fast_trip_bk in H. cbv zeta in H. exact (dolen_bk_msg _ _ _ _ _ _ _ _ H). Qed.

Lemma iterZ_res_inv : forall {A B} (P : B -> Prop) n (step : A -> A + B) dflt a,
  (forall a, P (dflt a)) -> (forall a b, step a = inr b -> P b) -> P (iterZ n step dflt a).
Proof.
  intros A B P n step dflt a Hd Hs. rewrite iterZ_nat. generalize (Z.to_nat n) as k. intros k. revert a.
  induction k as [|k IH]; intros a; cbn [iterK_nat]; [apply Hd|].
  destruct (step a) as [a'|b] eqn:E; [apply IH | exact (Hs a b E)].
Qed.

Lemma inflate_fast_bk_msg : forall s c r,
  ic_msg (w_c (inflate_fast_bk (mkW s c r))) = ic_msg c \/ fast_msg (ic_msg (w_c (inflate_fast_bk (mkW s c r)))).
Proof.
  intros s c r. rewrite inflate_fast_bk_eq.
  assert (HL : forall f md g, ff_loop_bk s c r = (f, Some (md, Some g)) -> fast_msg g).
  { unfold ff_loop_bk. apply (iterZ_res_inv (fun res => forall f md g, res = (f, Some (md, Some g)) -> fast_msg g)).
    - intros a f md g E. discriminate E.
    - intros a b E f md g Eb. subst b.
      destruct (fast_trip_bk _ s a) as [f'|f' md' [g'|]] eqn:Ef.
      + destruct (_ && _); discriminate E.
      + injection E as <- <- <-. exact (fast_trip_bk_msg _ _ _ _ _ _ Ef).
      + discriminate E. }
  destruct (ff_loop_bk s c r) as [f mm] eqn:EL. post_open.
  - right. exact (HL _ _ _ eq_refl).
  - left. reflexivity.
  - left. reflexivity.
Qed.
