(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DGzTrailLive — J2-G2 (d): the gzip trailer pair with live symbols (g-residue,           ).

    [DZTrailLive.pair_deflate_trailer_live] is the zlib trailer (wrap 1, two [putShortMSB]s) after
    [deflate_fast] / [deflate_slow], whose pairs leave live symbols ([em_inv]).  The gzip trailer writes eight
    single bytes (CRC-32 then ISIZE, little-endian); S5 masks each with [& 255], RT's [put_byte] applies [u8].  This
    file adds the one-byte step at [dst_rel] ([dst_put_byte], BrZKit's [dst_putShortMSB] at one byte), the gzip
    trailer pair [pair_deflate_trailer_live_gz], and [pair_deflate_trailer_live_w] for either wrapper, which is
    what [BrBlocks] calls once [mt_inv] allows wrap 2. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DTreeDefs Core.Bridge.DEmit.BrSendAll Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrStored
  Core.Bridge.DEmit.BrFbKit Core.Bridge.DEmit.BrZKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader
  Core.Bridge.DEmit.DZTrailLive.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  One byte on both sides                                                *)
(* ------------------------------------------------------------------------- *)

Theorem dst_put_byte : forall s t pre_out pre_in c c',
  dst_rel s t pre_out pre_in -> room s 1 -> Base.u8 c = Base.u8 c' ->
  (0 < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.ds_pending s + 1 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s) ->
  dst_rel (ubsan_halts.Z.DeflateState.put_byte s c) (RtDeflate14.setD_ts (RtDeflate14.put_byte c' (RtDeflate14.d_ts t))
    t) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte s c) =
    ubsan_halts.Z.DeflateState.ds_pending s + 1
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateState.put_byte s c) = 0.
Proof.
  intros s t pre_out pre_in c c' Hrel [Hpo Hroom] Ec Hsym.
  pose proof Hrel as (Hg & Hl & Hb & Hs & Ht & Hm).
  pose proof (pending_put_byte s c) as N1.
  pose proof (pblen_put_byte s c) as L1.
  pose proof (po_put_byte s c) as O1.
  split; [|split; [lia | congruence]].
  unfold dst_rel. split; [|split; [|split; [|split; [|split]]]].
  - destruct (gl_rel s (ubsan_halts.Z.DeflateState.put_byte s c) t (RtDeflate14.setD_ts (RtDeflate14.put_byte c'
    (RtDeflate14.d_ts t)) t)
                ltac:(rewrite gl_put_byte; reflexivity) ltac:(rewrite L1; reflexivity)
                eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [G _]. exact G.
  - destruct (gl_rel s (ubsan_halts.Z.DeflateState.put_byte s c) t (RtDeflate14.setD_ts (RtDeflate14.put_byte c'
    (RtDeflate14.d_ts t)) t)
                ltac:(rewrite gl_put_byte; reflexivity) ltac:(rewrite L1; reflexivity)
                eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [_ L]. exact L.
  - unfold RtDeflate14.put_byte. rewrite d_ts_setD_ts', ts_bw_set_bw'.
    rewrite <- (DZHeader.bw_put_byte_u8 _ _ (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) Ec).
    apply br_put_byte; [exact Hb | split; [exact Hpo | lia]].
  - destruct Hs as (Hsn0 & Hsr & Hsb & Hsz & Hsp). unfold sym_rel. cbv zeta.
    rewrite d_ts_setD_ts'. unfold RtDeflate14.put_byte. rewrite ts_symnext_set_bw', ts_symbuf_set_bw'.
    rewrite sym_next_put_byte, L1.
    assert (EL : ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.put_byte s c) =
      ubsan_halts.Z.DeflateState.ds_lit_bufsize s)
      by (exact (proj1 (gl_fields' _ _ (gl_put_byte s c)))).
    assert (EE : ubsan_halts.Z.DeflateState.ds_sym_end (ubsan_halts.Z.DeflateState.put_byte s c) =
      ubsan_halts.Z.DeflateState.ds_sym_end s)
      by (exact (proj2 (gl_fields' _ _ (gl_put_byte s c)))).
    rewrite EL, EE.
    split; [exact Hsn0|]. split; [exact Hsr|].
    split; [|split; [exact Hsz | intros Hi; rewrite O1, N1; specialize (Hsym Hi); lia]].
    intros i Hi. assert (Hsy : ubsan_halts.Z.DeflateState.ds_pending s + 1 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize
      s) by (apply Hsym; lia).
    rewrite ubsan_halts.Z.RefDeflSafeI2.sym_buf_get_put_byte by lia. apply Hsb. exact Hi.
  - apply tree_rel_trel. rewrite d_ts_setD_ts'. unfold RtDeflate14.put_byte. apply trel_set_bw'.
    apply (trel_nbw s); [rewrite nbw_put_byte; reflexivity | exact Ht].
  - unfold strm_rel in *. cbv zeta in *. rewrite strm_put_byte. exact Hm.
Qed.

(** A run of byte writes: S5 reached [s] from [s0], RT's trees state is [T] over [t0]'s other fields, and [k] more
    bytes fit below the symbol area. *)
Definition lrel (s0 : ubsan_halts.Z.DeflateState.deflate_state) (t0 : RtDeflate14.DSt) (s :
  ubsan_halts.Z.DeflateState.deflate_state) (T : PngModel.Trees.TSt)
                (pre_out pre_in : list Z) (k : Z) : Prop :=
  dst_rel s (RtDeflate14.setD_ts T t0) pre_out pre_in /\ room s k
  /\ (0 < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.ds_pending s + k <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s)
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s0)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid s = ubsan_halts.Z.DeflateState.ds_bi_valid s0
  /\ ubsan_halts.Z.DeflateState.ds_strm s = ubsan_halts.Z.DeflateState.ds_strm s0
  /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize s = ubsan_halts.Z.DeflateState.ds_lit_bufsize s0
  /\ ubsan_halts.Z.DeflateState.ds_pending s + k = ubsan_halts.Z.DeflateState.ds_pending s0 + 10.

Lemma setD_ts_eta : forall t, RtDeflate14.setD_ts (RtDeflate14.d_ts t) t = t.
Proof. intros t. destruct t. reflexivity. Qed.

Lemma lrel_put_byte : forall s0 t0 s T pre_out pre_in k c c', 0 <= k ->
  lrel s0 t0 s T pre_out pre_in (k + 1) -> Base.u8 c = Base.u8 c' ->
  lrel s0 t0 (ubsan_halts.Z.DeflateState.put_byte s c) (RtDeflate14.put_byte c' T) pre_out pre_in k.
Proof.
  intros s0 t0 s T pre_out pre_in k c c' Hk (R & Hr & Hs & L & V & S & B & P) E.
  destruct (dst_put_byte s (RtDeflate14.setD_ts T t0) pre_out pre_in c c' R
              ltac:(destruct Hr as [Hpo Hr]; split; [exact Hpo | lia]) E
              ltac:(intros Hi; specialize (Hs Hi); lia)) as (R' & P' & O').
  rewrite d_ts_setD_ts', DZTrailLive.setD_ts_twice in R'.
  pose proof (pending_put_byte s c) as N1.
  pose proof (pblen_put_byte s c) as L1.
  pose proof (gl_fields' _ _ (gl_put_byte s c)) as (EL & _).
  split; [exact R'|].
  split; [destruct Hr as [Hpo Hr]; split; [exact O' | rewrite N1, L1; lia]|].
  split; [rewrite sym_next_put_byte, N1, EL; intros Hi; specialize (Hs Hi); lia|].
  split; [rewrite L1; exact L|].
  split; [unfold ubsan_halts.Z.DeflateState.put_byte; cbv zeta; autorewrite with s5f_pending s5f_pending_buf; exact V|].
  split; [rewrite strm_put_byte; exact S|].
  split; [rewrite EL; exact B|].
  rewrite N1. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The gzip trailer                                                      *)
(* ------------------------------------------------------------------------- *)

Theorem pair_deflate_trailer_live_gz : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 10 -> fp_ok s ->
  ubsan_halts.Z.DeflateState.ds_wrap s = 2 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
    ubsan_halts.Z.DeflateState.ds_pending s + 10 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  exists t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet (snd (ubsan_halts.Z.Deflate.deflate_trailer s)) t'
             /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel Hroom Hok Hw Hbv Hlbs.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  assert (Gw : ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t)
    by (destruct Hg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw & _); exact Gw).
  assert (Sti : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_in
    (ubsan_halts.Z.DeflateState.ds_strm s))
    by (destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & Sti & _); exact Sti).
  assert (Sad : RtDeflate14.zs_adler (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_adler
    (ubsan_halts.Z.DeflateState.ds_strm s))
    by (destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sad & _); exact Sad).
  rewrite ubsan_halts.Z.DeflateSafe.deflate_trailer_eq. unfold RtDeflate14.deflate_trailer. unfold
    ubsan_halts.Z.DeflateSafe.trailer_st. cbv zeta.
  rewrite <- Gw, Hw, Sad, Sti. cbn [Z.eqb Pos.eqb].
  set (a := ubsan_halts.Z.DeflateState.cs_adler (ubsan_halts.Z.DeflateState.ds_strm s)).
  set (ti := ubsan_halts.Z.DeflateState.cs_total_in (ubsan_halts.Z.DeflateState.ds_strm s)).
  (* the eight bytes *)
  match goal with |- context [RtDeflate14.flush_pending (RtDeflate14.setD_ts ?X t)] =>
    assert (HR : lrel s t
                   (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte
                      (ubsan_halts.Z.DeflateState.put_byte s (Z.land a 255)) (Z.land (Z.shiftr a 8) 255)) (Z.land
                        (Z.shiftr a 16) 255))
                      (Z.land (Z.shiftr a 24) 255)) (Z.land ti 255)) (Z.land (Z.shiftr ti 8) 255))
                      (Z.land (Z.shiftr ti 16) 255)) (Z.land (Z.shiftr ti 24) 255))
                   X pre_out pre_in 2);
    [| revert HR; generalize X as TS; intros TS HR] end.
  { do 8 (apply lrel_put_byte; [lia| |apply u8_land255]).
    rewrite <- (setD_ts_eta t) in Hrel at 1.
    split; [exact Hrel|].
    split; [exact Hroom|].
    split; [intros _; lia|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. lia. }
  destruct HR as (R2 & O2 & Hsy2 & L2 & V2 & S2 & B2 & P2).
  set (s2 := ubsan_halts.Z.DeflateState.put_byte _ (Z.land (Z.shiftr ti 24) 255)) in *.
  (* the flush *)
  assert (Hbv2 : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s2 <= 16) by (rewrite V2; exact Hbv).
  assert (Hp2 : ubsan_halts.Z.DeflateState.ds_pending s2 + 2 < 2 ^ 32).
  { pose proof Hok as (_ & Hlen32 & _). pose proof Hroom as (_ & Hr). lia. }
  assert (Hsym2 : 0 < ubsan_halts.Z.DeflateState.ds_sym_next s2 -> ubsan_halts.Z.DeflateState.ds_pending s2 + 2 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s2)
    by (intros Hi; specialize (Hsy2 Hi); lia).
  assert (Hfr2 : flush_room s2) by (right; exact O2).
  assert (Hok2 : fp_ok s2) by (unfold fp_ok in *; rewrite S2, L2; exact Hok).
  pose proof (dst_flush_pending' s2 _ pre_out pre_in R2 (proj1 O2) Hbv2 Hp2 Hsym2 Hfr2 Hok2) as H2.
  clearbody s2.
  revert H2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending s2) as x2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.setD_ts TS t)) as t2.
  intros t2 x2 H2.
  assert (Ew : ubsan_halts.Z.DeflateState.ds_wrap x2 = RtDeflate14.d_wrap t2)
    by (destruct H2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw2 & _) & _);
        exact Gw2).
  rewrite <- Ew.
  destruct (0 <? ubsan_halts.Z.DeflateState.ds_wrap x2); cbn [fst snd].
  - exists (RtDeflate14.setD_wrap (- ubsan_halts.Z.DeflateState.ds_wrap x2) t2).
    pose proof (DZHeader.dst_rel_wrap _ _ _ _ (- ubsan_halts.Z.DeflateState.ds_wrap x2) H2) as H3.
    split; [|exact H3].
    rewrite (DZHeader.pend_zlen _ _ _ _ H3).
    destruct (negb (ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.set_wrap x2 (-
      ubsan_halts.Z.DeflateState.ds_wrap x2)) =? 0)); reflexivity.
  - exists t2. split; [|exact H2].
    rewrite (DZHeader.pend_zlen _ _ _ _ H2). destruct (negb (ubsan_halts.Z.DeflateState.ds_pending x2 =? 0));
      reflexivity.
Qed.

(** Either wrapper: what [BrBlocks] needs once [mt_inv] allows wrap 2. *)
Theorem pair_deflate_trailer_live_w : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 10 -> fp_ok s ->
  (ubsan_halts.Z.DeflateState.ds_wrap s = 1 \/ ubsan_halts.Z.DeflateState.ds_wrap s = 2) -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 10 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  exists t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet (snd (ubsan_halts.Z.Deflate.deflate_trailer s)) t'
             /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel Hroom Hok [Hw|Hw] Hbv Hlbs.
  - exact (DZTrailLive.pair_deflate_trailer_live s t pre_out pre_in Hrel Hroom Hok Hw Hbv Hlbs).
  - exact (pair_deflate_trailer_live_gz s t pre_out pre_in Hrel Hroom Hok Hw Hbv Hlbs).
Qed.
