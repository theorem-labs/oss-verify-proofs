(*                         (date -u read          ; P2c of the deflateCopy plan): what fill_window leaves in
   [insert]. After any pass of its loop that reads input, the insert loop has run to its end: insert = 0, or
   lookahead + insert is below MIN_MATCH. A pass that finds no input changes nothing. So a state that enters with
   lookahead below MIN_MATCH leaves with lookahead still below MIN_MATCH, or with insert = 0, or with
   lookahead + insert below MIN_MATCH. deflateSetDictionary's outer loop needs this: when lookahead has reached
   MIN_MATCH after fill_window, insert is 0, so the positions its own insert loop adds are the only new ones.
   BESIDE the spine: every lemma here is new; DeflInvFw's proofs are not edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the insert loop has run to its end *)
Definition FWQ0 (s : deflate_state) : Prop :=
  ds_insert s = 0 \/ ds_lookahead s + ds_insert s < MIN_MATCH.

(** what fill_window keeps *)
Definition FWQ (s : deflate_state) : Prop := ds_lookahead s < MIN_MATCH \/ FWQ0 s.

Lemma ins_set_lookahead : forall s v, ds_insert (set_lookahead s v) = ds_insert s.
Proof. intros [] v; reflexivity. Qed.

Lemma fwi_q : forall f s str, 0 <= ds_insert s <= Z.of_nat f -> FWQ0 (fill_window_insert f s str).
Proof.
  induction f as [|f IH]; intros s str Hi.
  - left. cbn [fill_window_insert]. change (Z.of_nat 0) with 0 in Hi. lia.
  - rewrite fill_window_insert_step'.
    destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|Z0]; cbn [negb]; [left; exact Z0|].
    cbv zeta.
    destruct (fwi_step_fields s str) as (_ & E2 & _).
    destruct (Z.ltb_spec (ds_lookahead (fwi_step s str) + ds_insert (fwi_step s str)) MIN_MATCH) as [L|L].
    + right. exact L.
    + apply IH. rewrite E2. rewrite Nat2Z.inj_succ in Hi. lia.
Qed.

Lemma fw_insert_q : forall s, 0 <= ds_insert s -> FWQ0 (fw_insert s).
Proof.
  intros s Hi. unfold fw_insert.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s + ds_insert s)) as [G|G]; [| right; exact G].
  cbv zeta.
  match goal with |- FWQ0 (fill_window_insert _ ?x _) =>
    assert (E : ds_insert x = ds_insert s) by (destruct s; reflexivity) end.
  apply fwi_q. rewrite E. rewrite Z2Nat.id by exact Hi. lia.
Qed.

(** one pass of fill_window's loop *)
Lemma fw_body_q : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  FWQ s ->
  let '(s', brk) := fill_window_body s ws in FWQ s'.
Proof.
  intros ws hs s HW Hlook Hhm Hih POW P.
  rewrite fill_window_body_eq.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
  assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
  { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia).
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia. }
  destruct (Z.leb_spec (ws + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)) as [Sl|Ns]; cbv beta iota.
  - (* the window slides first: lookahead is kept, insert does not grow *)
    destruct (fw_slide_wf ws hs s (fw_more s) HW
                ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia) Hmore) as (HW1 & _).
    pose proof (wf_ins _ _ _ HW1) as Vins1.
    pose proof (fw_slide_fields s ws (fw_more s)) as SF. cbv zeta in SF.
    destruct SF as (_ & _ & _ & F4 & _ & _ & F7 & _).
    remember (fw_slide s ws (fw_more s)) as s1 eqn:Es1.
    assert (I1 : ds_insert s1 <= ds_insert s).
    { rewrite F7. destruct (Z.ltb_spec (ds_strstart s - ws) (ds_insert s)); lia. }
    assert (P1 : FWQ s1).
    { destruct P as [P|[P|P]].
      - left. rewrite F4. exact P.
      - right. left. lia.
      - right. right. rewrite F4. lia. }
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
    + exact P1.
    + match goal with |- context [read_buf ?a (RB_window ?o) ?m] =>
        pose proof (read_buf_fields a o m) as RB; destruct (read_buf a (RB_window o) m) as [s2 n] end.
      cbv beta iota zeta in RB.
      destruct RB as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&EI&_).
      cbv beta iota. right. apply fw_insert_q. rewrite ins_set_lookahead, EI. lia.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exact P.
    + match goal with |- context [read_buf ?a (RB_window ?o) ?m] =>
        pose proof (read_buf_fields a o m) as RB; destruct (read_buf a (RB_window o) m) as [s2 n] end.
      cbv beta iota zeta in RB.
      destruct RB as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&EI&_).
      cbv beta iota. right. apply fw_insert_q. rewrite ins_set_lookahead, EI. lia.
Qed.

Lemma fw_loop_q : forall ws hs f s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat f ->
  FWQ s -> FWQ (fill_window_loop f s ws).
Proof.
  intros ws hs f. induction f as [|f IH]; intros s HW Hlook Hhm Hih POW Hfuel P.
  { exact P. }
  cbn [fill_window_loop].
  pose proof (fw_body_facts ws hs s HW Hlook Hhm Hih POW) as BF.
  pose proof (fw_body_q ws hs s HW Hlook Hhm Hih POW P) as BP.
  destruct (fill_window_body s ws) as [s1 brk]. destruct BF as (HW1 & T1 & W1 & HM1 & IH1 & ST1 & Bt & Bf).
  destruct brk; [exact BP|].
  specialize (Bf eq_refl).
  destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [L|L]; [| cbn [andb]; exact BP].
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [andb negb]; [exact BP|].
  exact (IH s1 HW1 L HM1 IH1 POW ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia) BP).
Qed.

(** fill_window keeps FWQ (its last step touches only the window and high_water) *)
Theorem fill_window_q : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  FWQ s -> FWQ (fill_window s).
Proof.
  intros ws hs s HW Hlook Hhm Hih POW P. unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  assert (Hfuel : MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat 263)
    by (pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (fw_loop_facts ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel) as (HW1 & _).
  pose proof (fw_loop_q ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel P) as P1.
  set (s1 := fill_window_loop 263 s ws) in *.
  destruct (fw_high_facts ws hs s1 HW1) as (_ & _ & _ & _ & EL & _ & _ & _ & EI & _).
  unfold FWQ, FWQ0 in *. rewrite EL, EI. exact P1.
Qed.

(** the form deflateSetDictionary's loop uses: entered with lookahead below MIN_MATCH, a fill_window that brings
    lookahead to MIN_MATCH or more leaves insert = 0 *)
Corollary fill_window_ins0 : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_MATCH -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  MIN_MATCH <= ds_lookahead (fill_window s) -> 0 <= ds_insert (fill_window s) ->
  ds_insert (fill_window s) = 0.
Proof.
  intros ws hs s HW L Hhm Hih POW G I0.
  assert (Hlook : ds_lookahead s < MIN_LOOKAHEAD) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia).
  pose proof (fill_window_q ws hs s HW Hlook Hhm Hih POW (or_introl L)) as Q.
  unfold FWQ, FWQ0 in Q. destruct Q as [Q|[Q|Q]]; lia.
Qed.
