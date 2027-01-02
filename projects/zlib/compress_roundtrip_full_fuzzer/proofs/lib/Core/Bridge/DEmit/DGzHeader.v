(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DGzHeader — J2-G2 (e): the gzip header, S5 vs RT (g-residue,           ).

    The gzip twin of [DZHeader.pair_zlib_header].  S5 ([           ] [deflate_gzip_header], split at the flush
    by [DeflateSafe.gzhdr_st] / [deflate_gzip_header_eq]) resets the check to [crc32_init], writes the ten header
    bytes (XFL from the level and strategy), sets BUSY_STATE, flushes and decides its return; RT
    ([Deflate.v] [gzip_header]) does the same writes and leaves the flush and the pending test to
    [deflate_body]'s GZIP_STATE arm.

    Delivered: [pair_gzip_header], S5's [deflate_gzip_header] against RT's [gzip_header] followed by
    [deflate_body]'s flush and pending test: the states keep [dst_rel] (with [last_flush = -1] when bytes stay
    pending) and S5's early return is [Some Z_OK] exactly when RT's queue is non-empty.

    Side conditions as DZHeader's: no symbol pending, [room s 12] (ten bytes and [bi_flush]'s two), [fp_ok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.BrDFlush
  Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma level_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_level (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_level s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
  reflexivity. Qed.

Lemma strategy_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_strategy (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_strategy s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
  reflexivity. Qed.

(** The check reset, on both sides, at the same value. *)
Lemma dst_rel_adler : forall s t pre_out pre_in a,
  dst_rel s t pre_out pre_in ->
  dst_rel (ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_adler
    (ubsan_halts.Z.DeflateState.ds_strm s) a)) (RtDeflate14.setD_strm (RtDeflate14.setZ_adler a (RtDeflate14.d_strm t))
    t)
          pre_out pre_in.
Proof.
  intros s t pre_out pre_in a H. rel_unfold. rt_proj.
  autorewrite with s5f_strm s5c_adler.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma dst_rel_status : forall s t pre_out pre_in st,
  dst_rel s t pre_out pre_in -> dst_rel (ubsan_halts.Z.DeflateState.set_status s st) (RtDeflate14.setD_status st t)
    pre_out pre_in.
Proof.
  intros s t pre_out pre_in st H. rel_unfold. rt_proj. autorewrite with s5f_status.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma room_adler : forall s a k, room s k -> room (ubsan_halts.Z.DeflateState.set_strm s
  (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm s) a)) k.
Proof. intros s a k H. unfold room in *. autorewrite with s5f_strm. exact H. Qed.

Lemma fp_ok_adler : forall s a, fp_ok s -> fp_ok (ubsan_halts.Z.DeflateState.set_strm s
  (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm s) a)).
Proof. intros s a H. unfold fp_ok in *. autorewrite with s5f_strm s5c_adler. exact H. Qed.

Lemma sym_next_adler : forall s a, ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.DeflateState.set_strm s
  (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm s) a)) =
  ubsan_halts.Z.DeflateState.ds_sym_next s.
Proof. intros s a. autorewrite with s5f_strm. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The header bytes, before the flush                                    *)
(* ------------------------------------------------------------------------- *)

Lemma pair_gzhdr_st : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> room s 12 -> fp_ok s ->
  dst_rel (ubsan_halts.Z.DeflateSafe.gzhdr_st s) (RtDeflate14.gzip_header t) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.DeflateSafe.gzhdr_st s) = 0 /\ room
    (ubsan_halts.Z.DeflateSafe.gzhdr_st s) 2 /\ fp_ok (ubsan_halts.Z.DeflateSafe.gzhdr_st s).
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok.
  pose proof Hrel as (Hg & _ & _ & _ & _ & _).
  destruct Hg as (Glv & Gst & _).
  unfold ubsan_halts.Z.DeflateSafe.gzhdr_st, RtDeflate14.gzip_header. cbv zeta.
  (* the XFL byte reads the level and strategy, which byte writes and the check reset keep *)
  rewrite !level_put_byte, !strategy_put_byte.
  change (ubsan_halts.Z.DeflateState.ds_level (ubsan_halts.Z.DeflateState.set_strm s
    (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm s) ubsan_halts.Z.DeflateLz.crc32_init)))
    with (ubsan_halts.Z.DeflateState.ds_level s).
  change (ubsan_halts.Z.DeflateState.ds_strategy (ubsan_halts.Z.DeflateState.set_strm s
    (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm s) ubsan_halts.Z.DeflateLz.crc32_init)))
    with (ubsan_halts.Z.DeflateState.ds_strategy s).
  rewrite Glv, Gst.
  replace ubsan_halts.Z.DeflateLz.crc32_init with (Checksum.crc32_z 0 true 0 []) by reflexivity.
  set (sa := ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_adler
    (ubsan_halts.Z.DeflateState.ds_strm s) (Checksum.crc32_z 0 true 0 []))).
  set (ta := RtDeflate14.setD_strm (RtDeflate14.setZ_adler (Checksum.crc32_z 0 true 0 []) (RtDeflate14.d_strm t)) t).
  assert (Ha : dst_rel sa ta pre_out pre_in) by (apply dst_rel_adler; exact Hrel).
  assert (Hsna : ubsan_halts.Z.DeflateState.ds_sym_next sa = 0) by (unfold sa; rewrite sym_next_adler; exact Hsn).
  assert (Hra : room sa 12) by (apply room_adler; exact Hroom).
  assert (Hoka : fp_ok sa) by (apply fp_ok_adler; exact Hok).
  match goal with |- context [RtDeflate14.setD_status _ (RtDeflate14.setD_ts ?X ta)] =>
    assert (HR : hrel sa (RtDeflate14.d_ts ta) (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
      (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                   (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte sa 31) 139) 8) 0) 0) 0) 0) 0)
                   (if Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 9 then 2
                    else if Z.leb Z_HUFFMAN_ONLY (Chunk.dg_strategy (RtDeflate14.d_cfg t)) || Z.ltb (Chunk.dg_level
                      (RtDeflate14.d_cfg t)) 2
                         then 4 else 0)) ubsan_halts.Z.DeflateState.OS_CODE) X 2);
    [| revert HR; generalize X as TS; intros TS HR] end.
  { do 10 (apply hrel_put_byte; [lia| |reflexivity]).
    apply hrel_start; [exact (proj1 (proj2 (proj2 Ha))) | exact Hra]. }
  destruct HR as (F & T & B & R).
  pose proof (dst_rel_bw4 _ _ _ _ _ _ Ha Hsna F T B) as H1.
  pose proof (fp_ok_bw4 _ _ F Hoka) as Hok1.
  destruct (bw4_proj _ _ F) as (_ & _ & _ & Esn).
  split; [apply dst_rel_status; exact H1|].
  unfold room, fp_ok in *. autorewrite with s5f_status.
  split; [rewrite Esn; exact Hsna|]. split; [exact R | exact Hok1].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem pair_gzip_header : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> room s 12 -> fp_ok s ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.gzip_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) = 0.
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok. cbv zeta.
  destruct (pair_gzhdr_st s t pre_out pre_in Hrel Hsn Hroom Hok) as (H1 & Hsn1 & Hr1 & Hok1).
  pose proof (dst_flush_pending _ _ _ _ H1 Hsn1 (or_intror Hr1) Hok1) as H2.
  pose proof (flush_sym_next (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) as Hsn2. rewrite Hsn1 in Hsn2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_gzip_header_eq. cbv zeta.
  revert H2 Hsn2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) as t2.
  intros t2 s2 H2 Hsn2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|].
    autorewrite with s5f_last_flush. exact Hsn2.
  - split; [exact H2|]. split; [reflexivity | exact Hsn2].
Qed.
