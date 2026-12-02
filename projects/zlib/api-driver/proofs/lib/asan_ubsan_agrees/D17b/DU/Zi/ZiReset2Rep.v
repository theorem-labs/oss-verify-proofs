(*         (Part D, ZI_RESET2,           ): inflateReset2's result state and its representation.
   - [ir2_post s wr w]: the state after inflateReset2 accepted windowBits (wrap wr, wbits w, then inflateReset);
     [ir2_free_st s]: the state with its window freed (the zfree branch). [ir2_reset_model] ties ir2_post to the model's
     inflateReset (pc-inflate's r_model).
   - SEQ across the call: [ir2_seq] / [ir2_seq_f] (kept / freed window), given WDW of the result: [ir2_wdw] / [ir2_wdw_f]
     for wbits 0 and 8 .. 15 (E1's WDW: wbits 0 .. 23;            re-cut on E1, the WDW_W0 interim gone).
   - the exact part's pieces for the result: isk_ranges, isk_inv, isk_apart.
   pc-inflate's reset kit (rk_upd, rw_upd, zrk, r_model, rkp) is cited, not copied. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiResetU.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                          speed (                step 1; proof only) *)
Import ListNotations.
Open Scope Z_scope.

Definition ir2_free_st (s : inflate_state) : inflate_state := iset_window (iset_window_blk s None) (arr_make 0 0).
(* zlib 1.4 (inflate.c l.176-177, Inflate.inflateReset2): state->reqwrap = state->wrap = wrap;
   state->reqbits = state->wbits = windowBits; [ir2_set] is the state those four stores leave *)
Definition ir2_set (s : inflate_state) (wr w : Z) : inflate_state := iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w.
Definition ir2_post (s : inflate_state) (wr w : Z) : inflate_state := rk_upd (rw_upd (ir2_set s wr w)).

(** the projections through ir2_post / ir2_free_st *)
Ltac ir2p := unfold ir2_post, ir2_set, ir2_free_st, rk_upd, rw_upd; cbn [iset_mode iset_last iset_wrap iset_havedict iset_flags
  iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold
  iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen
  iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

Lemma ir2_reset_model : forall s z wr w, Inflate.inflateStateCheck s = false ->
  Inflate.inflateReset ivar_ref (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w) z
  = (ir2_post s wr w, zrk (ir2_set s wr w) z, Z_OK).
Proof.
  (*               speed (proof only): CK for the set state first, the goal in r_model's own shape, then r_model by explicit unfolds (speed try 2) *)
  intros s z wr w CK.
  assert (CK' : Inflate.inflateStateCheck (ir2_set s wr w) = false) by (rewrite <- CK; reflexivity).
  pose proof (r_model (ir2_set s wr w) z CK') as R.
  unfold InflateApi2.inflateReset_m in R. unfold ir2_post. unfold ir2_set in R |- *. exact R.
Qed.

(** the requested pair of the result is the pair the call stored *)
Lemma ir2_post_rq : forall s wr w, is_reqwrap (ir2_post s wr w) = wr /\ is_reqbits (ir2_post s wr w) = w.
Proof. intros s wr w. split; reflexivity. Qed.

Lemma ir2_arr0 : arr_len (arr_make 0 0) = 0.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** WDW of the result *)
(* ===================================================================== *)
Lemma ir2_wdw : forall s wr w, InflateIeq.WDW s -> 0 <= w <= 15 ->
  match is_window_blk s with Some _ => is_wbits s = w | None => True end -> InflateIeq.WDW (ir2_post s wr w).
Proof.
  intros s wr w WD WR KW. unfold InflateIeq.WDW in *. destruct WD as (W1 & W2 & W3 & W4 & W5 & W6). ir2p.
  split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  destruct (is_window_blk s) as [b|].
  - destruct W6 as (W6 & _). rewrite <- KW. split; [exact W6| left; reflexivity].
  - destruct W6 as (_ & W6). split; [reflexivity| exact W6].
Qed.

Lemma ir2_wdw_f : forall s wr w, 0 <= w <= 15 -> InflateIeq.WDW (ir2_post (ir2_free_st s) wr w).
Proof.
  intros s wr w WR. unfold InflateIeq.WDW. ir2p.
  split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  split; [reflexivity| exact ir2_arr0].
Qed.

(* ===================================================================== *)
(** ** SEQ across the call *)
(* ===================================================================== *)
Lemma ir2_seq : forall s1 s2 wr w, InflateIeq.SEQ s1 s2 -> InflateIeq.WDW (ir2_post s1 wr w) ->
  InflateIeq.SEQ (ir2_post s1 wr w) (ir2_post s2 wr w).
Proof.
  intros s1 s2 wr w SQ WD'. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; ir2p; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].   (* E1: the was clause *)
  split; [intros H; exfalso; revert H; ir2p; vm_compute; intros [H|H]; discriminate H|].   (* F1: the length premise is a disjunction *)
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [ir2p; exact A1|]. split; [ir2p; exact A2|]. split; [ir2p; exact A3|]. split; [ir2p; exact A4|].
  split; [ir2p; unfold LENLENS, HEAD; intros H; lia|].
  split; [ir2p; unfold CODELENS, HEAD; intros H; lia|].
  split; [ir2p; intros _ i Hi; lia|].
  split; [ir2p; intros i Hi; lia|].
  (* SEQ respec: the have-in-SYNC conjunct is off at HEAD *)
  split; [exact WD'| intros H; exfalso; revert H; ir2p; vm_compute; discriminate].
Qed.

Lemma ir2_seq_f : forall s1 s2 wr w, InflateIeq.SEQ s1 s2 -> InflateIeq.WDW (ir2_post (ir2_free_st s1) wr w) ->
  InflateIeq.SEQ (ir2_post (ir2_free_st s1) wr w) (ir2_post (ir2_free_st s2) wr w).
Proof.
  intros s1 s2 wr w SQ WD'. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; ir2p; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].   (* E1: the was clause *)
  split; [intros H; exfalso; revert H; ir2p; vm_compute; intros [H|H]; discriminate H|].   (* F1: the length premise is a disjunction *)
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].
  split; [ir2p; exact A1|]. split; [ir2p; exact A2|]. split; [ir2p; exact A3|]. split; [ir2p; reflexivity|].
  split; [ir2p; unfold LENLENS, HEAD; intros H; lia|].
  split; [ir2p; unfold CODELENS, HEAD; intros H; lia|].
  split; [ir2p; intros _ i Hi; lia|].
  split; [ir2p; intros i Hi; lia|].
  (* SEQ respec: the have-in-SYNC conjunct is off at HEAD *)
  split; [exact WD'| intros H; exfalso; revert H; ir2p; vm_compute; discriminate].
Qed.

(* ===================================================================== *)
(** ** the exact part's facts for the result *)
(* ===================================================================== *)
Lemma ir2_ranges : forall s wr w, isk_ranges s -> 0 <= wr <= 7 -> 0 <= w <= 15 -> isk_ranges (ir2_post s wr w).
Proof. intros s wr w RG WR W. unfold isk_ranges in *. ir2p. unfold HEAD, SYNC. conj_map2 RG. Qed.

Lemma ir2_ranges_f : forall s, isk_ranges s -> isk_ranges (ir2_free_st s).
Proof.
  intros s RG. unfold isk_ranges in *. unfold ir2_free_st.
  cbn [iset_window iset_window_blk is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
    is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
    is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
    is_self_blk is_reqwrap is_reqbits].
  repeat match type of RG with
  | (forall i, 0 <= i < arr_len (is_window _) -> _) /\ ?B => destruct RG as [_ RG]; split; [rewrite ir2_arr0; intros i Hi; lia|]
  | ?A /\ ?B => let H := fresh in destruct RG as [H RG]; split; [exact H|]
  end.
  exact RG.
Qed.

Lemma ir2_inv : forall s wr w S W, isk_inv s S W -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s = w) ->
  isk_inv (ir2_post s wr w) S W.
Proof.
  intros s wr w S W (I1 & I2 & I3 & I4 & I5 & _) WR KW. unfold isk_inv. ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; destruct (I5 WNZ) as (J1 & J2 & J3 & J4); rewrite <- (KW WNZ); split; [lia| exact (conj J2 (conj J3 J4))]|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma ir2_inv_f : forall s wr w S W, isk_inv s S W -> isk_inv (ir2_post (ir2_free_st s) wr w) S 0.
Proof.
  intros s wr w S W (I1 & I2 & I3 & _). unfold isk_inv. ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [split; reflexivity|].
  split; [intros H; exfalso; apply H; reflexivity|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma ir2_apart : forall s wr w pv S W, isk_apart pv S W s -> isk_apart pv S W (ir2_post s wr w).
Proof. intros s wr w pv S W AP. unfold isk_apart in *. ir2p. exact AP. Qed.

Lemma ir2_apart_f : forall s wr w pv S W, isk_apart pv S W s -> isk_apart pv S 0 (ir2_post (ir2_free_st s) wr w).
Proof.
  intros s wr w pv S W (A1 & _). unfold isk_apart. split; [exact A1| intros H; exfalso; apply H; reflexivity].
Qed.
