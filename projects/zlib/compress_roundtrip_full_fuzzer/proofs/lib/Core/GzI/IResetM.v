(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IResetM — inflateReset on the line's model, for H1d's reset bridge (       , gzio H1d D1; image-free, so the
      plain and the ASan bridge share it)

    The line's DU/Zi/ZiResetU model half, over spec/zmodel's [Inflate.inflateReset] at any variant with the aux fields
    (dmax / sane / back; [ivar_ref] and [ivar_16] both), and GzI/IRepS's pure facts:
    - [rw_upd] / [rk_upd] / [zrk]: inflateReset is the window counters to 0, then inflateResetKeep ([r_model]);
    - SEQ across the reset ([seq_rw], [seq_rk], ZiResetU's proofs);
    - IRepS's facts kept: [isk_rangesS], [isk_invS] at any placement, and gzio's three state facts (head 0, the wrap
      kept, mode HEAD <> SYNC);
    - the call invariants kept ([ui_reset], [wcl_reset]): UR through the ranges, the rest by InflateInvApi.reset_ok. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRepS.
Local Open Scope Z_scope.

(** ** the model's equations *)
Definition rw_upd (s : inflate_state) : inflate_state := iset_wnext (iset_whave (iset_wsize s 0) 0) 0.

Definition rk_upd (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax (iset_flags
    (iset_havedict (iset_last (iset_mode (iset_total s 0) HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

Definition zrk (s : inflate_state) (z : zstrm) : zstrm :=
  let z1 := zs_set_msg MSG_NULL (zs_set_total_in 0 (zs_set_total_out 0 z)) in
  if negb (is_wrap s =? 0) then zs_set_adler (Z.land (is_wrap s) 1) z1 else z1.

Lemma r_model : forall iv s z, iv_aux iv = true -> inflateStateCheck s = false ->
  inflateReset iv s z = (rk_upd (rw_upd s), zrk s z, Z_OK).
Proof.
  intros iv s z AX CK. unfold inflateReset, inflateResetKeep, auxp. cbv zeta. rewrite CK.
  replace (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with false by (symmetry; exact CK).
  rewrite AX. reflexivity.
Qed.

Lemma check_of_ranges : forall s, isk_rangesS s -> inflateStateCheck s = false.
Proof.
  intros s (M & _). unfold inflateStateCheck. apply Bool.orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.

(** the projections through rk_upd *)
Ltac rkp := unfold rk_upd; cbn [iset_back iset_sane iset_next iset_distcode iset_lencode iset_bits iset_hold iset_head iset_dmax
  iset_flags iset_havedict iset_last iset_mode iset_total
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Ltac rwp := unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].

(** ** SEQ across the reset (ZiResetU's seq_rk / seq_rw) *)
Lemma seq_rk : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rk_upd s1) (rk_upd s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; rkp; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; intros [H|H]; discriminate H|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [rkp; unfold LENLENS, HEAD; intros H; lia|].
  split; [rkp; unfold CODELENS, HEAD; intros H; lia|].
  split; [rkp; intros _ i Hi; lia|].
  split; [exact WD|].
  split; [| intros H; exfalso; revert H; rkp; vm_compute; discriminate].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & _ & W3). split; [exact W1|]. split; [reflexivity| exact W3].
Qed.

Lemma seq_rw : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rw_upd s1) (rw_upd s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk]; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact WA|]. split; [exact LE|]. split; [exact LB|]. split; [exact LD|].
  split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [exact LN|]. split; [exact CL|]. split; [exact CD|].
  split; [intros i Hi; exfalso; change (is_whave (rw_upd s1)) with 0 in Hi; lia|].
  split; [| unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize is_mode is_have]; exact HVo].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & W2 & _ & _ & _ & W6).
  unfold rw_upd. cbn [iset_wnext iset_whave iset_wsize is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window].
  split; [exact W1|]. split; [exact W2|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  destruct (is_window_blk s1); [destruct W6 as (W6 & _); split; [exact W6| left; reflexivity]
                                | destruct W6 as (_ & W6); split; [reflexivity| exact W6]].
Qed.

Lemma seq_reset : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rk_upd (rw_upd s1)) (rk_upd (rw_upd s2)).
Proof. intros s1 s2 SQ. apply seq_rk, seq_rw, SQ. Qed.

(** ** IRepS's pure facts across the reset *)
Ltac conj_map2 H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2];
      split; [first [exact H1 | lia | (vm_compute; reflexivity) | (vm_compute; split; discriminate)] | conj_map2 H2]
  | _ => first [exact H | lia | (vm_compute; reflexivity)]
  end.

Lemma isk_rangesS_reset : forall s, isk_rangesS s -> isk_rangesS (rk_upd (rw_upd s)).
Proof.
  intros s RG. assert (RW : isk_rangesS (rw_upd s)) by (unfold isk_rangesS in *; rwp; conj_map2 RG).
  unfold isk_rangesS in *. rkp. unfold HEAD, SYNC. conj_map2 RW.
Qed.

Lemma isk_invS_reset : forall placed s S W pv, isk_invS placed s S W pv -> isk_invS placed (rk_upd (rw_upd s)) S W pv.
Proof.
  intros placed s S W pv (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & _). unfold isk_invS.
  do 8 (split; [assumption|]).
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma state_facts_reset : forall s, is_wrap s = 6 ->
  is_head (rk_upd (rw_upd s)) = 0 /\ is_wrap (rk_upd (rw_upd s)) = 6 /\ is_mode (rk_upd (rw_upd s)) <> SYNC.
Proof. intros s HW. split; [reflexivity|]. split; [exact HW|]. rkp. unfold HEAD, SYNC. lia. Qed.

(** ** the call invariants across the reset *)
Lemma ui_reset : forall iv s (z : zstrm), iv_aux iv = true -> inflateStateCheck s = false ->
  InflateInvCall.UI s -> InflateInvCall.UI (rk_upd (rw_upd s)).
Proof.
  intros iv s z AX CK (UR & SI & _ & _).
  pose proof SI as (_ & _ & (A1 & A2 & A3) & _).
  destruct (InflateInvApi.reset_ok iv s z _ _ _ (r_model iv s z AX CK) eq_refl A1 A2 A3) as (SI' & BS' & CK').
  split; [| exact (conj SI' (conj BS' CK'))].
  unfold InflateInvCall.UR in *. destruct UR as (SR & BH & WM).
  split; [| split].
  - unfold InflateInv.SRNGq in *. rkp. rwp. unfold HEAD, SYNC in *. conj_map2 SR.
  - rkp. cbn. lia.
  - rkp. rwp. destruct (is_window_blk s); destruct WM as (WL & _).
    all: split; [exact WL| first [left; reflexivity| reflexivity]].
Qed.

Lemma wcl_reset : forall s, InflateInvW.WCL s -> InflateInvW.WCL (rk_upd (rw_upd s)).
Proof.
  intros s WC. unfold InflateInvW.WCL in *. rkp. rwp. intros W0. destruct (WC W0) as (WR & _ & WB).
  split; [exact WR|]. split; [left; reflexivity| exact WB].
Qed.
