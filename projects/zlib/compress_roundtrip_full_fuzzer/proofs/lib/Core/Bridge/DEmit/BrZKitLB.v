(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                       with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrZKit — byte writes and [flush_pending] at the level of [dst_rel].

    The zlib trailer ([DZTrailLive], the live-symbol case of pair D9) writes
    whole bytes into the pending queue ([putShortMSB]) and then flushes it.
    [dst_putShortMSB] relates the
    byte writes on both sides; [dst_flush_pending'] is [BrDFlush]'s
    [dst_flush_pending] without its empty-symbol-buffer premise: when
    symbols are live it asks that the queue (and the at most two bytes
    [bi_flush] adds) stay below the symbol area, which is all that zlib's
    overlay argument needs at the trailer. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrSendAllLB Core.Bridge.DEmit.BrStoredLB Core.Bridge.DEmit.BrDFlush
  Core.Bridge.DEmit.BrFbKitLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  S5 frames                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma d_ts_setD_ts' : forall x t, RtDeflate14.d_ts (RtDeflate14.setD_ts x t) = x.
Proof. reflexivity. Qed.
Lemma ts_bw_set_bw' : forall b ts, PngModel.Trees.ts_bw (PngModel.Trees.set_bw b ts) = b.
Proof. reflexivity. Qed.
Lemma ts_symnext_set_bw' : forall b ts, PngModel.Trees.ts_symnext (PngModel.Trees.set_bw b ts) =
  PngModel.Trees.ts_symnext ts.
Proof. reflexivity. Qed.
Lemma ts_symbuf_set_bw' : forall b ts, PngModel.Trees.ts_symbuf (PngModel.Trees.set_bw b ts) = PngModel.Trees.ts_symbuf
  ts.
Proof. reflexivity. Qed.
Lemma trel_set_bw' : forall s ts b, trel s ts -> trel s (PngModel.Trees.set_bw b ts).
Proof. intros s ts b H. exact H. Qed.
Lemma gl_fields' : forall a b, gl_view a = gl_view b ->
  ubsan_halts.Z.DeflateState.ds_lit_bufsize a = ubsan_halts.Z.DeflateState.ds_lit_bufsize b /\
    ubsan_halts.Z.DeflateState.ds_sym_end a = ubsan_halts.Z.DeflateState.ds_sym_end b.
Proof. intros a b E. unfold gl_view in E. injection E. intros. split; assumption. Qed.

Lemma gl_put_byte : forall s c, gl_view (ubsan_halts.Z.DeflateState.put_byte s c) = gl_view s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte, gl_view. cbv zeta. autorewrite with s5f_pending
  s5f_pending_buf. reflexivity. Qed.

Lemma strm_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_strm s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
  reflexivity. Qed.

Lemma sym_next_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_sym_next s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
  reflexivity. Qed.

Lemma po_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_pending_out s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
  reflexivity. Qed.

Lemma fp_pb_eq : forall s, ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateLz.flush_pending s) =
  ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.bi_flush s).
Proof.
  intros s. unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits. cbv zeta.
  generalize (ubsan_halts.Z.Trees.bi_flush s) as s1. intros s1.
  split_ifs; autorewrite with s5f_pending s5f_strm s5f_pending_out; reflexivity.
Qed.

(** [bi_flush] writes at most [pending_buf[pending]] and [pending_buf[pending + 1]]. *)
Lemma bi_flush_pb_frame : forall s j, ubsan_halts.Z.DeflateState.ds_pending s + 2 <= j ->
  arr_get (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.bi_flush s)) j = arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) j.
Proof.
  intros s j Hj. unfold ubsan_halts.Z.Trees.bi_flush, ubsan_halts.Z.Trees.put_short,
    ubsan_halts.Z.DeflateState.put_byte. cbv zeta.
  split_ifs; bw6_fields; rewrite ?arr_get_set_other by lia; reflexivity.
Qed.

(** The queue only shrinks, up to the at most two bytes [bi_flush] adds. *)
Lemma fp_sum : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_pending s -> ubsan_halts.Z.DeflateState.ds_pending s + 2 < 2
  ^ 32 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  0 <= ubsan_halts.Z.DeflateState.ds_pending_out s -> 0 <= ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.flush_pending s) +
    ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s)
  <= ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s + 2.
Proof.
  intros s Hp Hp32 Hbv Hpo Hav. destruct (bi_flush_facts s Hbv) as (P1 & P2 & P3 & P4).
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits. cbv zeta.
  revert P1 P2 P3 P4. generalize (ubsan_halts.Z.Trees.bi_flush s) as s1. intros s1 P1 P2 P3 P4.
  assert (Hav1 : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) by (rewrite P3;
    exact Hav).
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_pending s1)) by lia.
  destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1))
    (ubsan_halts.Z.DeflateState.ds_pending s1)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0) as
    [E0|E0]; [lia|].
    autorewrite with s5f_pending s5f_strm s5f_pending_out.
    destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_pending s1 - ubsan_halts.Z.DeflateState.cs_avail_out
      (ubsan_halts.Z.DeflateState.ds_strm s1)) 0); cbv iota;
      autorewrite with s5f_pending s5f_strm s5f_pending_out; lia.
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_pending s1) 0) as [E0|E0]; [lia|].
    autorewrite with s5f_pending s5f_strm s5f_pending_out.
    replace (ubsan_halts.Z.DeflateState.ds_pending s1 - ubsan_halts.Z.DeflateState.ds_pending s1) with 0 by lia. cbn
      [Z.eqb].
    autorewrite with s5f_pending s5f_strm s5f_pending_out. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  [putShortMSB] on both sides                                           *)
(* ------------------------------------------------------------------------- *)

Theorem dst_putShortMSB : forall s t pre_out pre_in b,
  dst_rel s t pre_out pre_in -> room s 2 ->
  (0 < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.ds_pending s + 2 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s) ->
  dst_rel (ubsan_halts.Z.DeflateLz.putShortMSB s b) (RtDeflate14.setD_ts (RtDeflate14.putShortMSB b (RtDeflate14.d_ts
    t)) t) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.putShortMSB s b) =
    ubsan_halts.Z.DeflateState.ds_pending s + 2
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.putShortMSB s b) = 0.
Proof.
  intros s t pre_out pre_in b Hrel [Hpo Hroom] Hsym.
  pose proof Hrel as (Hg & Hl & Hb & Hs & Ht & Hm).
  unfold ubsan_halts.Z.DeflateLz.putShortMSB. cbv zeta.
  set (c1 := Z.shiftr b 8). set (c2 := Z.land b 255).
  pose proof (pending_put_byte s c1) as N1. pose proof (pending_put_byte (ubsan_halts.Z.DeflateState.put_byte s c1) c2)
    as N2.
  pose proof (pblen_put_byte s c1) as L1. pose proof (pblen_put_byte (ubsan_halts.Z.DeflateState.put_byte s c1) c2) as
    L2.
  pose proof (po_put_byte s c1) as O1. pose proof (po_put_byte (ubsan_halts.Z.DeflateState.put_byte s c1) c2) as O2.
  split; [|split; [lia | congruence]].
  unfold dst_rel. split; [|split; [|split; [|split; [|split]]]].
  - destruct (gl_rel s (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte s c1) c2) t
    (RtDeflate14.setD_ts (RtDeflate14.putShortMSB b (RtDeflate14.d_ts t)) t)
                ltac:(rewrite !gl_put_byte; reflexivity) ltac:(rewrite L2, L1; reflexivity)
                eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [G _]. exact G.
  - destruct (gl_rel s (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte s c1) c2) t
    (RtDeflate14.setD_ts (RtDeflate14.putShortMSB b (RtDeflate14.d_ts t)) t)
                ltac:(rewrite !gl_put_byte; reflexivity) ltac:(rewrite L2, L1; reflexivity)
                eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [_ L]. exact L.
  - unfold RtDeflate14.putShortMSB. rewrite d_ts_setD_ts', ts_bw_set_bw'.
    apply br_put_byte; [apply br_put_byte; [exact Hb | split; lia] | split; [rewrite O1; exact Hpo | lia]].
  - destruct Hs as (Hsn0 & Hsr & Hsb & Hsz & Hsp). unfold sym_rel. cbv zeta.
    rewrite d_ts_setD_ts'. unfold RtDeflate14.putShortMSB. rewrite ts_symnext_set_bw', ts_symbuf_set_bw'.
    rewrite !sym_next_put_byte, L2, L1.
    assert (EL : ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.put_byte
      (ubsan_halts.Z.DeflateState.put_byte s c1) c2) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s)
      by (exact (proj1 (gl_fields' _ _ (eq_trans (gl_put_byte _ c2) (gl_put_byte s c1))))).
    assert (EE : ubsan_halts.Z.DeflateState.ds_sym_end (ubsan_halts.Z.DeflateState.put_byte
      (ubsan_halts.Z.DeflateState.put_byte s c1) c2) = ubsan_halts.Z.DeflateState.ds_sym_end s)
      by (exact (proj2 (gl_fields' _ _ (eq_trans (gl_put_byte _ c2) (gl_put_byte s c1))))).
    assert (EL1 : ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.put_byte s c1) =
      ubsan_halts.Z.DeflateState.ds_lit_bufsize s)
      by (exact (proj1 (gl_fields' _ _ (gl_put_byte s c1)))).
    rewrite EL, EE.
    split; [exact Hsn0|]. split; [exact Hsr|].
    split; [|split; [exact Hsz | intros Hi; rewrite O2, O1, N2, N1; specialize (Hsym Hi); lia]].
    intros i Hi. assert (Hsy : ubsan_halts.Z.DeflateState.ds_pending s + 2 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize
      s) by (apply Hsym; lia).
    rewrite ubsan_halts.Z.RefDeflSafeI2.sym_buf_get_put_byte by (rewrite ?N1, ?EL1; lia).
    rewrite ubsan_halts.Z.RefDeflSafeI2.sym_buf_get_put_byte by lia. apply Hsb. exact Hi.
  - apply tree_rel_trel. rewrite d_ts_setD_ts'. unfold RtDeflate14.putShortMSB. apply trel_set_bw'.
    apply (trel_nbw s); [rewrite !nbw_put_byte; reflexivity | exact Ht].
  - unfold strm_rel in *. cbv zeta in *. rewrite !strm_put_byte. exact Hm.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  [flush_pending] with live symbols                                     *)
(* ------------------------------------------------------------------------- *)

Theorem dst_flush_pending' : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 2 < 2 ^ 32 ->
  (0 < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.ds_pending s + 2 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s) ->
  flush_room s -> fp_ok s ->
  dst_rel (ubsan_halts.Z.DeflateLz.flush_pending s) (RtDeflate14.flush_pending t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel Hpo0 Hbv Hp32 Hsym Hfr Hok.
  pose proof Hrel as (Hg & Hl & Hb & Hs & Ht & Hm).
  pose proof Hm as Hm'. unfold strm_rel in Hm'. cbv zeta in Hm'.
  destruct Hm' as (_ & _ & _ & _ & _ & _ & Hout & Hav & _ & Htot & _).
  destruct (br_flush_pending s t pre_out (conj Hb (conj Hout (conj Hav Htot))) Hfr Hok)
    as (Hb' & Hout' & Hav' & Htot').
  destruct (rt_flush_pending_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 &
                                          F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22).
  pose proof (flush_pending_pb_len s) as PL.
  destruct (flush_pending_strm_in s) as (S1 & S2 & S3 & S4 & S5' & S6).
  pose proof (fp_sum s ltac:(destruct Hb as ((_ & P & _) & _); exact P) Hp32 Hbv ltac:(lia) ltac:(destruct Hok as (A & _); exact A)) as SUM.
  unfold dst_rel. split; [|split; [|split; [|split; [|split]]]].
  - unfold geom_rel in *. cbv zeta in *. rewrite F1, F2, F3, F4, PL.
    rewrite flush_pending_shape. bw6_fields. exact Hg.
  - unfold lz_rel in *. cbv zeta in *. rewrite F5. rewrite flush_pending_shape. bw6_fields. exact Hl.
  - exact Hb'.
  - destruct Hs as (Hsn0 & Hsr & Hsb & Hsz & Hsp). unfold sym_rel. cbv zeta.
    rewrite F19, F18, PL. unfold ubsan_halts.Z.DeflateState.sym_buf_get.
    rewrite (flush_pending_shape s). bw6_fields.
    split; [exact Hsn0|]. split; [exact Hsr|].
    split; [|split; [exact Hsz | intros Hi; specialize (Hsym Hi); lia]].
    intros i Hi. rewrite fp_pb_eq, bi_flush_pb_frame by (specialize (Hsym ltac:(lia)); lia).
    apply Hsb. exact Hi.
  - unfold tree_rel in *. cbv zeta in *.
    rewrite F11, F12, F13, F14, F15, F16, F17, F20, F21, F22.
    rewrite flush_pending_shape. bw6_fields. exact Ht.
  - unfold strm_rel in *. cbv zeta in *.
    destruct Hm as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12).
    rewrite S1, S2, S3, S4, S5', S6, F6, F7, F8, F9, F10.
    split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|].
    repeat split; assumption.
Qed.

