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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Trees DeflateLz Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields asan_agrees.Bridge.BrBits asan_agrees.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import BrDFlush DTrStored DZHeader.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module DZ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.
Module DSf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.

(* ------------------------------------------------------------------------- *)
(* 1.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma level_put_byte : forall s c, DS.ds_level (DS.put_byte s c) = DS.ds_level s.
Proof. intros s c. unfold DS.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. reflexivity. Qed.

Lemma strategy_put_byte : forall s c, DS.ds_strategy (DS.put_byte s c) = DS.ds_strategy s.
Proof. intros s c. unfold DS.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. reflexivity. Qed.

(** The check reset, on both sides, at the same value. *)
Lemma dst_rel_adler : forall s t pre_out pre_in a,
  dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_strm s (DS.cset_adler (DS.ds_strm s) a)) (RD.setD_strm (RD.setZ_adler a (RD.d_strm t)) t)
          pre_out pre_in.
Proof.
  intros s t pre_out pre_in a H. rel_unfold. rt_proj.
  autorewrite with s5f_strm s5c_adler.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma dst_rel_status : forall s t pre_out pre_in st,
  dst_rel s t pre_out pre_in -> dst_rel (DS.set_status s st) (RD.setD_status st t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in st H. rel_unfold. rt_proj. autorewrite with s5f_status.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma room_adler : forall s a k, room s k -> room (DS.set_strm s (DS.cset_adler (DS.ds_strm s) a)) k.
Proof. intros s a k H. unfold room in *. autorewrite with s5f_strm. exact H. Qed.

Lemma fp_ok_adler : forall s a, fp_ok s -> fp_ok (DS.set_strm s (DS.cset_adler (DS.ds_strm s) a)).
Proof. intros s a H. unfold fp_ok in *. autorewrite with s5f_strm s5c_adler. exact H. Qed.

Lemma sym_next_adler : forall s a, DS.ds_sym_next (DS.set_strm s (DS.cset_adler (DS.ds_strm s) a)) = DS.ds_sym_next s.
Proof. intros s a. autorewrite with s5f_strm. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The header bytes, before the flush                                    *)
(* ------------------------------------------------------------------------- *)

Lemma pair_gzhdr_st : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> room s 12 -> fp_ok s ->
  dst_rel (DSf.gzhdr_st s) (RD.gzip_header t) pre_out pre_in
  /\ DS.ds_sym_next (DSf.gzhdr_st s) = 0 /\ room (DSf.gzhdr_st s) 2 /\ fp_ok (DSf.gzhdr_st s).
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok.
  pose proof Hrel as (Hg & _ & _ & _ & _ & _).
  destruct Hg as (Glv & Gst & _).
  unfold DSf.gzhdr_st, RD.gzip_header. cbv zeta.
  (* the XFL byte reads the level and strategy, which byte writes and the check reset keep *)
  rewrite !level_put_byte, !strategy_put_byte.
  change (DS.ds_level (DS.set_strm s (DS.cset_adler (DS.ds_strm s) DL.crc32_init))) with (DS.ds_level s).
  change (DS.ds_strategy (DS.set_strm s (DS.cset_adler (DS.ds_strm s) DL.crc32_init))) with (DS.ds_strategy s).
  rewrite Glv, Gst.
  replace DL.crc32_init with (Checksum.crc32_z 0 true 0 []) by reflexivity.
  set (sa := DS.set_strm s (DS.cset_adler (DS.ds_strm s) (Checksum.crc32_z 0 true 0 []))).
  set (ta := RD.setD_strm (RD.setZ_adler (Checksum.crc32_z 0 true 0 []) (RD.d_strm t)) t).
  assert (Ha : dst_rel sa ta pre_out pre_in) by (apply dst_rel_adler; exact Hrel).
  assert (Hsna : DS.ds_sym_next sa = 0) by (unfold sa; rewrite sym_next_adler; exact Hsn).
  assert (Hra : room sa 12) by (apply room_adler; exact Hroom).
  assert (Hoka : fp_ok sa) by (apply fp_ok_adler; exact Hok).
  match goal with |- context [RD.setD_status _ (RD.setD_ts ?X ta)] =>
    assert (HR : hrel sa (RD.d_ts ta) (DS.put_byte (DS.put_byte (DS.put_byte (DS.put_byte (DS.put_byte
                   (DS.put_byte (DS.put_byte (DS.put_byte (DS.put_byte (DS.put_byte sa 31) 139) 8) 0) 0) 0) 0) 0)
                   (if Z.eqb (RC.dg_level (RD.d_cfg t)) 9 then 2
                    else if Z.leb Z_HUFFMAN_ONLY (RC.dg_strategy (RD.d_cfg t)) || Z.ltb (RC.dg_level (RD.d_cfg t)) 2
                         then 4 else 0)) DS.OS_CODE) X 2);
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
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> room s 12 -> fp_ok s ->
  let t2 := RD.flush_pending (RD.gzip_header t) in
  let nz := negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts t2))) =? 0) in
  dst_rel (fst (DZ.deflate_gzip_header s)) (if nz then RD.setD_lastflush (-1) t2 else t2) pre_out pre_in
  /\ snd (DZ.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ DS.ds_sym_next (fst (DZ.deflate_gzip_header s)) = 0.
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok. cbv zeta.
  destruct (pair_gzhdr_st s t pre_out pre_in Hrel Hsn Hroom Hok) as (H1 & Hsn1 & Hr1 & Hok1).
  pose proof (dst_flush_pending _ _ _ _ H1 Hsn1 (or_intror Hr1) Hok1) as H2.
  pose proof (flush_sym_next (DSf.gzhdr_st s)) as Hsn2. rewrite Hsn1 in Hsn2.
  rewrite DSf.deflate_gzip_header_eq. cbv zeta.
  revert H2 Hsn2.
  generalize (DL.flush_pending (DSf.gzhdr_st s)) as s2.
  generalize (RD.flush_pending (RD.gzip_header t)) as t2.
  intros t2 s2 H2 Hsn2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (DS.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|].
    autorewrite with s5f_last_flush. exact Hsn2.
  - split; [exact H2|]. split; [reflexivity | exact Hsn2].
Qed.
