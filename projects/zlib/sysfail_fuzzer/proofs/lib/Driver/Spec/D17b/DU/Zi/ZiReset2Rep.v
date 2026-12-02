(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiResetU.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    

Open Scope Z_scope.

Definition ir2_free_st (s : inflate_state) : inflate_state := iset_window (iset_window_blk s None) (arr_make 0 0).

Definition ir2_set (s : inflate_state) (wr w : Z) : inflate_state := iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w.

Definition ir2_post (s : inflate_state) (wr w : Z) : inflate_state := rk_upd (rw_upd (ir2_set s wr w)).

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
   
  intros s z wr w CK.
  assert (CK' : Inflate.inflateStateCheck (ir2_set s wr w) = false) by (rewrite <- CK; reflexivity).
  pose proof (r_model (ir2_set s wr w) z CK') as R.
  

  assert (EQ : forall s0 z0, InflateApi2.inflateReset_m s0 z0 = Inflate.inflateReset ivar_ref s0 z0) by reflexivity.
  rewrite EQ in R. exact R.
Qed.

Lemma ir2_arr0 : arr_len (arr_make 0 0) = 0.
Proof. reflexivity. Qed.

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

Lemma ir2_seq : forall s1 s2 wr w, InflateIeq.SEQ s1 s2 -> InflateIeq.WDW (ir2_post s1 wr w) ->
  InflateIeq.SEQ (ir2_post s1 wr w) (ir2_post s2 wr w).
Proof.
  intros s1 s2 wr w SQ WD'. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; ir2p; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].    
  split; [intros H; exfalso; revert H; ir2p; vm_compute; intros [H|H]; discriminate H|].    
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
   
  split; [exact WD'| intros H; exfalso; revert H; ir2p; vm_compute; discriminate].
Qed.

Lemma ir2_seq_f : forall s1 s2 wr w, InflateIeq.SEQ s1 s2 -> InflateIeq.WDW (ir2_post (ir2_free_st s1) wr w) ->
  InflateIeq.SEQ (ir2_post (ir2_free_st s1) wr w) (ir2_post (ir2_free_st s2) wr w).
Proof.
  intros s1 s2 wr w SQ WD'. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; ir2p; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; ir2p; vm_compute; discriminate|].    
  split; [intros H; exfalso; revert H; ir2p; vm_compute; intros [H|H]; discriminate H|].    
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
   
  split; [exact WD'| intros H; exfalso; revert H; ir2p; vm_compute; discriminate].
Qed.
