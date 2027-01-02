(*              (Part D, RDI partial un-hold:           /       ,                    ), DRAFT until srep_def r16 is cut:
   deflateSetDictionary and the drafted RDI. The call writes the stream, the window, prev, head, ins_h, strstart,
   block_start, insert, lookahead, high_water, match_start (fill_window and its hash inserts), and resets the match state
   (prev_length = match_length = MIN_MATCH - 1, match_available = 0); wrap is set to 0 for the run and restored. FRAME:
   every other field equal (stated over fields, never over the RDI's text), from DeflInvFw's fill_window frame
   (fwz_fill_window) and the setters. Model-level, image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvKeep DeflInvFw.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** a fixed stream for the frame's zeroing *)
Definition cs0 : cstrm := mkCS (arr_of_list nil) 0 0 nil 0 0 0 0 0 0.

(** FRAME: the state with the fields the call writes zeroed (fill_window's, via DeflInvFw.fwzap, plus the stream, wrap
    and the match state) *)
Definition dict_rest (s : deflate_state) : deflate_state :=
  set_strm (set_wrap (set_match_available (set_match_length (set_prev_length (DeflInvFw.fwzap s) 0) 0) 0) 0) cs0.

Lemma dict_rest_fill_window : forall s, dict_rest (fill_window s) = dict_rest s.
Proof. intros s. unfold dict_rest. rewrite DeflInvFw.fwz_fill_window. reflexivity. Qed.

Local Ltac drk := intros [] *; reflexivity.
Lemma dict_rest_strm : forall s v, dict_rest (set_strm s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_wrap : forall s v, dict_rest (set_wrap s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_ma : forall s v, dict_rest (set_match_available s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_ml : forall s v, dict_rest (set_match_length s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_pl : forall s v, dict_rest (set_prev_length s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_look : forall s v, dict_rest (set_lookahead s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_ins : forall s v, dict_rest (set_insert s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_bs : forall s v, dict_rest (set_block_start s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_ss : forall s v, dict_rest (set_strstart s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_head : forall s v, dict_rest (set_head s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_prev : forall s v, dict_rest (set_prev s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_ih : forall s v, dict_rest (set_ins_h s v) = dict_rest s. Proof. drk. Qed.

(*                         (slid      , for       ): 1.4's CLEAR_HASH also stores slid := 0 *)
Lemma dict_rest_slid : forall s v, dict_rest (set_slid s v) = dict_rest s. Proof. drk. Qed.
Lemma dict_rest_clear_hash : forall s, dict_rest (clear_hash s) = dict_rest s.
Proof. intros s. unfold clear_hash. cbv zeta. rewrite dict_rest_slid, !dict_rest_head. reflexivity. Qed.

Lemma dict_rest_inner : forall f s str n, dict_rest (fst (setdict_inner f s str n)) = dict_rest s.
Proof.
  induction f as [|f IH]; intros s str n; [reflexivity|].
  cbn [setdict_inner]. cbv zeta.
  destruct (negb _); [rewrite IH|]; cbn [fst]; rewrite dict_rest_head, dict_rest_prev, dict_rest_ih; reflexivity.
Qed.

Lemma dict_rest_outer : forall f s, dict_rest (setdict_outer f s) = dict_rest s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|].
  cbn [setdict_outer]. destruct (MIN_MATCH <=? ds_lookahead s); [| reflexivity].
  cbv zeta. destruct (setdict_inner _ s _ _) as [s1 str1] eqn:E.
  rewrite IH, dict_rest_fill_window, dict_rest_look, dict_rest_ss.
  pose proof (dict_rest_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s)
                (ds_lookahead s - (MIN_MATCH - 1))) as R.
  rewrite E in R. exact R.
Qed.

(** the refusals (the state with the call's stream) and the run *)
Definition dict_run (s : deflate_state) (dictionary : list Z) : deflate_state :=
  let dictLength := zlength dictionary in
  let wrap := ds_wrap s in
  let s := if Z.eqb wrap 1
           then set_strm s (cset_adler (ds_strm s) (adler32_upd (cs_adler (ds_strm s)) dictionary))
           else s in
  let s := set_wrap s 0 in
  let '(s, dict) :=
    if Z.leb (ds_w_size s) dictLength then
      let s := if Z.eqb wrap 0 then
                 let s := clear_hash s in
                 let s := set_strstart s 0 in
                 let s := set_block_start s 0 in
                 set_insert s 0
               else s in
      (s, zskipn (dictLength - ds_w_size s) dictionary)
    else (s, dictionary) in
  let saved := ds_strm s in
  let s := set_strm s (cset_avail_in (cset_next_in (cset_input saved (arr_of_list dict)) 0) (zlength dict)) in
  let s := fill_window s in
  let s := setdict_outer (Z.to_nat (zlength dict + 2)) s in
  let s := set_strstart s (ds_strstart s + ds_lookahead s) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  let s := set_strm s st in
  set_wrap s wrap.

Lemma dict_cases : forall s zc dictionary s' zr, deflateSetDictionary_m s zc dictionary = (s', zr) ->
  let s0 := set_strm s (cstrm_of_call zc) in
  (s' = s0 /\ zr_rc zr = Z_STREAM_ERROR)
  \/ (deflateStateCheck s0 = false /\ ds_wrap s <> 2 /\ (ds_wrap s = 1 -> ds_status s = INIT_STATE) /\ ds_lookahead s = 0
      /\ s' = dict_run s0 dictionary /\ zr_rc zr = Z_OK).
Proof.
  intros s zc dictionary s' zr E s0. revert E. unfold deflateSetDictionary_m. cbv zeta. fold s0.
  destruct (deflateStateCheck s0) eqn:C; [intros E; apply pair_equal_spec in E as [<- <-]; left; split; reflexivity|].
  destruct ((ds_wrap s0 =? 2) || ((ds_wrap s0 =? 1) && negb (ds_status s0 =? INIT_STATE)) || negb (ds_lookahead s0 =? 0))
    eqn:B; [intros E; apply pair_equal_spec in E as [<- <-]; left; split; reflexivity|].
  intros E. right. apply orb_false_iff in B as [B B3]. apply orb_false_iff in B as [B1 B2].
  apply Z.eqb_neq in B1. apply negb_false_iff, Z.eqb_eq in B3.
  split; [reflexivity|]. split; [exact B1|]. split.
  { intros W. destruct (ds_status s0 =? INIT_STATE) eqn:ES; [apply Z.eqb_eq in ES; exact ES|].
    exfalso. assert (W1 : (ds_wrap s0 =? 1) = true) by (apply Z.eqb_eq; exact W).
    rewrite W1 in B2. discriminate B2. }
  split; [exact B3|].
  unfold dict_run. cbv zeta.
  match type of E with context [match ?e with (_, _) => _ end] => destruct e as [s1 d1] eqn:EX end.
  apply pair_equal_spec in E as [<- <-]. split; reflexivity.
Qed.

(** FRAME of the run *)
Lemma dict_rest_run : forall s dictionary, dict_rest (dict_run s dictionary) = dict_rest s.
Proof.
  intros s dictionary. unfold dict_run. cbv zeta.
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s1 d1] eqn:E end.
  rewrite dict_rest_wrap, dict_rest_strm, dict_rest_ma, dict_rest_ml, dict_rest_pl, dict_rest_look, dict_rest_ins,
    dict_rest_bs, dict_rest_ss, dict_rest_outer, dict_rest_fill_window, dict_rest_strm.
  assert (R1 : dict_rest s1 = dict_rest s).
  { revert E. destruct (ds_w_size _ <=? zlength dictionary); intros E; apply pair_equal_spec in E as [<- _];
      [destruct (ds_wrap s =? 0); [rewrite dict_rest_ins, dict_rest_bs, dict_rest_ss, dict_rest_clear_hash|]|];
      rewrite dict_rest_wrap; destruct (ds_wrap s =? 1); try rewrite dict_rest_strm; reflexivity. }
  exact R1.
Qed.

Corollary dict_frame : forall s zc dictionary s' zr, deflateSetDictionary_m s zc dictionary = (s', zr) ->
  dict_rest s' = dict_rest s.
Proof.
  intros s zc dictionary s' zr E. destruct (dict_cases s zc dictionary s' zr E) as [(-> & _)|(_ & _ & _ & _ & -> & _)].
  - apply dict_rest_strm.
  - rewrite dict_rest_run. apply dict_rest_strm.
Qed.

(** the written fields: the match state reset, the window's tail taken into the past, wrap kept *)
Lemma dict_written : forall s dictionary,
  let s' := dict_run s dictionary in
  ds_wrap s' = ds_wrap s /\ ds_lookahead s' = 0 /\ ds_prev_length s' = MIN_MATCH - 1
  /\ ds_match_length s' = MIN_MATCH - 1 /\ ds_match_available s' = 0 /\ ds_block_start s' = ds_strstart s'.
Proof.
  intros s dictionary s'. unfold s', dict_run. cbv zeta.
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s1 d1] end.
  repeat split.
Qed.
