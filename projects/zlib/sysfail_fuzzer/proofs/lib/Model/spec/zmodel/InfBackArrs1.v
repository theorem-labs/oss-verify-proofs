(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvKit InfBack InflateIeq.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Definition wa (s : inflate_state) (L W C : arr) : inflate_state := iset_codes (iset_work (iset_lens s L) W) C.
Definition wwa (w : iw) (L W C : arr) : iw := mkW (wa (w_s w) L W C) (w_c w) (w_r w).

 
Definition amap {A} (L W C : arr) (a : ares A) : ares A :=
  match a with
  | ARun x w => ARun x (wwa w L W C)
  | ALeave w => ALeave (wwa w L W C)
  | ARet rc w => ARet rc (wwa w L W C)
  end.

Ltac wa_red := cbv beta iota zeta delta [wa wwa amap] in *.

Lemma wa_wa : forall s L W C L' W' C', wa (wa s L W C) L' W' C' = wa s L' W' C'.
Proof. intros s L W C L' W' C'. destruct s; reflexivity. Qed.

Lemma wa_self : forall s, wa s (is_lens s) (is_work s) (is_codes s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

 
Lemma NEEDBITS_wa : forall n s c r L W C,
  NEEDBITS n (mkW (wa s L W C) c r) = amap L W C (NEEDBITS n (mkW s c r)).
Proof.
  intros n s c r L W C. destruct (NEEDBITS_free n s (wa s L W C) c c r eq_refl) as [E K]. rewrite E.
  destruct (NEEDBITS n (mkW s c r)) as [u w|w|rc w]; destruct K as (r' & -> & _); reflexivity.
Qed.



Ltac nb2 :=
  lazymatch goal with |- ?A = ?B =>
    match A with context [NEEDBITS ?n (mkW ?s2 ?c ?r)] =>
    match B with context [NEEDBITS n (mkW ?s1 c r)] =>
      let E := fresh "E" in let K := fresh "K" in
      destruct (NEEDBITS_free n s1 s2 c c r eq_refl) as [E K]; rewrite E; clear E;
      destruct (NEEDBITS n (mkW s1 c r)) as [[] ?w|?w|?rc ?w];
      destruct K as (?r' & -> & _); cbn [reput]
    end end
  end.

Ltac dst s :=
  destruct s as [f_mode f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave f_wnext
                 f_window f_window_blk f_hold f_bits f_length f_offset f_extra f_lencode f_distcode f_lenbits f_distbits
                 f_ncode f_nlen f_ndist f_have f_next f_lens f_work f_codes f_sane f_back f_was f_self_blk f_reqwrap f_reqbits].

 
 
 

Lemma back_type_am_wa : forall s c r L W C,
  back_type_am (mkW (wa s L W C) c r) = amap L W C (back_type_am (mkW s c r)).
Proof.
  intros s c r L W C. dst s. unfold back_type_am, amap, wwa, wa. wred.
  destruct (negb (f_last =? 0)); wred; [reflexivity|].
  nb2; wred; [| reflexivity | reflexivity].
  repeat match goal with |- context [if ?b then _ else _] => destruct b; wred end; reflexivity.
Qed.

Lemma back_stored_am_wa : forall s c r L W C,
  back_stored_am (mkW (wa s L W C) c r) = amap L W C (back_stored_am (mkW s c r)).
Proof.
  intros s c r L W C. dst s. unfold back_stored_am, amap, wwa, wa. wred.
  nb2; wred; [| reflexivity | reflexivity].
  repeat match goal with |- context [if ?b then _ else _] => destruct b; wred end; reflexivity.
Qed.

 
 
 

Lemma set_ret_wa : forall w rc L W C, set_ret (wwa w L W C) rc = wwa (set_ret w rc) L W C.
Proof. intros [s c r] rc L W C. reflexivity. Qed.

Lemma null_in_wa : forall w L W C, null_in (wwa w L W C) = wwa (null_in w) L W C.
Proof. intros [s c r] L W C. reflexivity. Qed.

Lemma refill_wa : forall w bytes L W C, refill (wwa w L W C) bytes = wwa (refill w bytes) L W C.
Proof. intros [s c r] bytes L W C. reflexivity. Qed.

Lemma stored_copy_wa : forall w L W C, stored_copy (wwa w L W C) = wwa (stored_copy w) L W C.
Proof. intros [s c r] L W C. destruct s; reflexivity. Qed.

Lemma put_byte_wa : forall w v L W C, put_byte (wwa w L W C) v = wwa (put_byte w v) L W C.
Proof. intros [s c r] v L W C. destruct s; reflexivity. Qed.

Lemma match_copy_trip_wa : forall w L W C, match_copy_trip (wwa w L W C) = wwa (match_copy_trip w) L W C.
Proof.
  intros [s c r] L W C. dst s. unfold match_copy_trip, wwa, wa. wred.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma setmode_wa : forall w m L W C,
  wset_s (wwa w L W C) (iset_mode (w_s (wwa w L W C)) m) = wwa (wset_s w (iset_mode (w_s w) m)) L W C.
Proof. intros [s c r] m L W C. destruct s; reflexivity. Qed.

 
Lemma room_upd_wa : forall s c r L W C,
  mkW (iset_whave (wa s L W C) (is_wsize (wa s L W C))) c (irset_left (irset_put r 0) (is_wsize (wa s L W C)))
  = wwa (mkW (iset_whave s (is_wsize s)) c (irset_left (irset_put r 0) (is_wsize s))) L W C.
Proof. intros s c r L W C. destruct s; reflexivity. Qed.

 
Lemma wa_window : forall s L W C, is_window (wa s L W C) = is_window s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_wsize : forall s L W C, is_wsize (wa s L W C) = is_wsize s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_mode : forall s L W C, is_mode (wa s L W C) = is_mode s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_length : forall s L W C, is_length (wa s L W C) = is_length s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_self_blk : forall s L W C, is_self_blk (wa s L W C) = is_self_blk s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
