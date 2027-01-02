(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MReadBuf — group M: pair D17a, [read_buf], S5 vs RT.

    S5's [read_buf] ([Z/DeflateLz.v:73]) copies [len = min size avail_in]
    bytes from the call's input array at [next_in], either into the window at
    an offset ([RB_window off]) or onto the call's output ([RB_next_out]),
    updates the Adler-32 check, and advances [next_in] / [total_in].  RT's
    ([Spec/PngModel/Deflate.v:287]) returns the bytes and moves them from the
    unread list to the consumed list; its callers blit them into the window
    ([fw_step], [dst_tail]) or append them to [zs_out] ([dst_step]).

    The premises are the stream ones only: the checksum is none, Adler-32 or
    CRC-32 ([rb_ok]: wrap 0, 1 or 2; J2-G2 added 2, through
    [BrCrc.br_crc32_upd]), [total_in] does not wrap, and a window write fits
    S5's window (S5 drops a write past its end, RT's closure does not). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrAdler Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.BrCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Slice kit                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma m_slice_nat_app : forall {A} n m (a : parr A) o,
  arr_slice_nat a o n ++ arr_slice_nat a (o + Z.of_nat n) m = arr_slice_nat a o (n + m).
Proof.
  induction n as [|n IH]; intros m a o.
  - cbn [arr_slice_nat app Nat.add]. rewrite Z.add_0_r. reflexivity.
  - cbn [arr_slice_nat app Nat.add]. f_equal.
    replace (o + Z.of_nat (S n)) with ((o + 1) + Z.of_nat n) by lia. apply IH.
Qed.

Lemma m_slice_app : forall (a : arr) o n m, 0 <= n -> 0 <= m ->
  arr_slice a o n ++ arr_slice a (o + n) m = arr_slice a o (n + m).
Proof.
  intros a o n m Hn Hm. unfold arr_slice.
  replace (Z.to_nat (n + m)) with (Z.to_nat n + Z.to_nat m)%nat by lia.
  rewrite <- m_slice_nat_app. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma m_slice_in : forall (a : arr) o n b,
  In b (arr_slice a o n) -> exists k, 0 <= k < n /\ b = arr_get a (o + k).
Proof.
  intros a o n b H. unfold arr_slice in H.
  apply In_nth with (d := 0) in H. destruct H as (k & Hk & Hb).
  rewrite arr_slice_nat_length in Hk. rewrite arr_slice_nat_nth in Hb by exact Hk.
  exists (Z.of_nat k). split; [lia | symmetry; exact Hb].
Qed.

Lemma m_slice_bytes : forall (a : arr) o n,
  (forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256) ->
  0 <= o -> o + n <= arr_len a -> bytes (arr_slice a o n).
Proof.
  intros a o n Ha Ho Hn b Hb. apply m_slice_in in Hb as (k & Hk & ->). apply Ha. lia.
Qed.

Lemma m_map_u8_bytes : forall l, bytes l -> map Base.u8 l = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  cbn [map]. rewrite Base.u8_id by (apply H; left; reflexivity).
  rewrite IH by (intros b Hb; apply H; right; exact Hb). reflexivity.
Qed.

Lemma m_zlen_slice : forall (a : arr) o n, 0 <= n -> Chunk.zlen (arr_slice a o n) = n.
Proof. intros a o n Hn. change Chunk.zlen with (@zlength Z). rewrite arr_slice_length. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The two models' read_buf, as equations                                *)
(* ------------------------------------------------------------------------- *)

Definition s5_rb_strm (st : ubsan_halts.Z.DeflateState.cstrm) (wrap len : Z) (out : list Z) :
  ubsan_halts.Z.DeflateState.cstrm :=
  let bytes := arr_slice (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st) len in
  let st1 := ubsan_halts.Z.DeflateState.cset_out_rev (ubsan_halts.Z.DeflateState.cset_avail_in st
    (ubsan_halts.Z.DeflateState.cs_avail_in st - len))
                             (List.rev_append out (ubsan_halts.Z.DeflateState.cs_out_rev st)) in
  let st2 := if Z.eqb wrap 1 then ubsan_halts.Z.DeflateState.cset_adler st1 (ubsan_halts.Z.DeflateLz.adler32_upd
    (ubsan_halts.Z.DeflateState.cs_adler st1) bytes)
             else if Z.eqb wrap 2 then ubsan_halts.Z.DeflateState.cset_adler st1 (ubsan_halts.Z.DeflateLz.crc32_upd
               (ubsan_halts.Z.DeflateState.cs_adler st1) bytes)
             else st1 in
  ubsan_halts.Z.DeflateState.cset_total_in (ubsan_halts.Z.DeflateState.cset_next_in st2
    (ubsan_halts.Z.DeflateState.cs_next_in st2 + len))
                   (wrap64 (ubsan_halts.Z.DeflateState.cs_total_in st2 + len)).

(** The common shape of every RT read_buf result. *)
Lemma m_rt_read_buf_eq : forall wrap size st,
  let len := Z.min size (Chunk.zlen (RtDeflate14.zs_in st)) in
  len <> 0 ->
  RtDeflate14.read_buf wrap size st
  = (map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in st)),
     RtDeflate14.setZ_totalin (RtDeflate14.zs_totalin st + len)
       (RtDeflate14.setZ_adler (if Z.eqb wrap 1
                       then Checksum.adler32_z (RtDeflate14.zs_adler st) false
                              (map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in st)))
                       else if Z.eqb wrap 2
                       then Checksum.crc32_z_at (RtDeflate14.zs_adler st) 0
                              (map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in st)))
                       else RtDeflate14.zs_adler st)
         (RtDeflate14.setZ_done (RtDeflate14.zs_done st ++ map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in st)))
           (RtDeflate14.setZ_in (skipn (Z.to_nat len) (RtDeflate14.zs_in st)) st)))).
Proof.
  intros wrap size st len Hl. unfold RtDeflate14.read_buf. cbv zeta.
  replace (if size <? Chunk.zlen (RtDeflate14.zs_in st) then size else Chunk.zlen (RtDeflate14.zs_in st)) with len
    by (subst len; destruct (Z.ltb_spec size (Chunk.zlen (RtDeflate14.zs_in st))); lia).
  destruct (Z.eqb_spec len 0); [contradiction|]. reflexivity.
Qed.

Lemma m_rt_read_buf_zero : forall wrap size st,
  Z.min size (Chunk.zlen (RtDeflate14.zs_in st)) = 0 -> RtDeflate14.read_buf wrap size st = ([], st).
Proof.
  intros wrap size st Hl. unfold RtDeflate14.read_buf. cbv zeta.
  replace (if size <? Chunk.zlen (RtDeflate14.zs_in st) then size else Chunk.zlen (RtDeflate14.zs_in st)) with 0
    by (destruct (Z.ltb_spec size (Chunk.zlen (RtDeflate14.zs_in st))); lia).
  reflexivity.
Qed.

Lemma m_s5_read_buf_window_eq : forall s off size,
  let len := Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) in
  len <> 0 ->
  ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size
  = (ubsan_halts.Z.DeflateState.set_strm (ubsan_halts.Z.DeflateState.set_window s (arr_upd
    (ubsan_halts.Z.DeflateState.ds_window s) off
                     (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                       (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) len)))
                 (s5_rb_strm (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s) len []),
                   len).
Proof.
  intros s off size len Hl. unfold ubsan_halts.Z.DeflateLz.read_buf. cbv zeta.
  replace (if size <? ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) then size else
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) with len
    by (subst len; destruct (Z.ltb_spec size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
      s))); lia).
  destruct (Z.eqb_spec len 0); [contradiction|].
  cbv beta iota. unfold s5_rb_strm. cbv zeta.
  rewrite ds_wrap__set_window.
  (* the S5 code builds the out_rev field unchanged: rev_append [] l = l *)
  destruct (ubsan_halts.Z.DeflateState.ds_wrap s =? 1); [|destruct (ubsan_halts.Z.DeflateState.ds_wrap s =? 2)];
    reflexivity.
Qed.

Lemma m_s5_read_buf_next_out_eq : forall s size,
  let len := Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) in
  len <> 0 ->
  ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size
  = (ubsan_halts.Z.DeflateState.set_strm s (s5_rb_strm (ubsan_halts.Z.DeflateState.ds_strm s)
    (ubsan_halts.Z.DeflateState.ds_wrap s) len
                     (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                       (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) len)), len).
Proof.
  intros s size len Hl. unfold ubsan_halts.Z.DeflateLz.read_buf. cbv zeta.
  replace (if size <? ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) then size else
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) with len
    by (subst len; destruct (Z.ltb_spec size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
      s))); lia).
  destruct (Z.eqb_spec len 0); [contradiction|].
  cbv beta iota. unfold s5_rb_strm, ubsan_halts.Z.DeflateState.cs_emit. cbv zeta.
  destruct (ubsan_halts.Z.DeflateState.ds_wrap s =? 1); [|destruct (ubsan_halts.Z.DeflateState.ds_wrap s =? 2)];
    reflexivity.
Qed.

Lemma m_s5_read_buf_zero : forall s dst size,
  Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) = 0 ->
    ubsan_halts.Z.DeflateLz.read_buf s dst size = (s, 0).
Proof.
  intros s dst size Hl. unfold ubsan_halts.Z.DeflateLz.read_buf. cbv zeta.
  replace (if size <? ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) then size else
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) with 0
    by (destruct (Z.ltb_spec size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)));
      lia).
  reflexivity.
Qed.

Lemma m_s5_rb_strm_fields : forall st w len out,
  ubsan_halts.Z.DeflateState.cs_input (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_input st
  /\ ubsan_halts.Z.DeflateState.cs_next_in (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_next_in st + len
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_avail_in st - len
  /\ ubsan_halts.Z.DeflateState.cs_out_rev (s5_rb_strm st w len out) = List.rev_append out
    (ubsan_halts.Z.DeflateState.cs_out_rev st)
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_avail_out st
  /\ ubsan_halts.Z.DeflateState.cs_total_in (s5_rb_strm st w len out) = wrap64 (ubsan_halts.Z.DeflateState.cs_total_in
    st + len)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_total_out st
  /\ ubsan_halts.Z.DeflateState.cs_data_type (s5_rb_strm st w len out) = ubsan_halts.Z.DeflateState.cs_data_type st
  /\ ubsan_halts.Z.DeflateState.cs_adler (s5_rb_strm st w len out)
     = (if Z.eqb w 1 then ubsan_halts.Z.DeflateLz.adler32_upd (ubsan_halts.Z.DeflateState.cs_adler st) (arr_slice
       (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st) len)
        else if Z.eqb w 2 then ubsan_halts.Z.DeflateLz.crc32_upd (ubsan_halts.Z.DeflateState.cs_adler st) (arr_slice
          (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st) len)
        else ubsan_halts.Z.DeflateState.cs_adler st).
Proof.
  intros st w len out. unfold s5_rb_strm. cbv zeta.
  destruct (Z.eqb w 1); [|destruct (Z.eqb w 2)]; repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The stream half                                                       *)
(* ------------------------------------------------------------------------- *)

(** After moving [len] bytes, the stream relation holds again with [out]
    appended on the S5 side and [outR] on the RT side. *)
Lemma m_rb_strm_rel : forall s t pre_out pre_in len out outR,
  strm_rel s t pre_out pre_in -> rb_ok t -> ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t ->
  0 < len <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) ->
  RtDeflate14.zs_out (RtDeflate14.d_strm t) ++ outR = pre_out ++ ubsan_halts.Z.DeflateState.cs_output
    (ubsan_halts.Z.DeflateState.ds_strm s) ++ out ->
  let dat := map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in (RtDeflate14.d_strm t))) in
  let z := RtDeflate14.d_strm t in
  strm_rel (ubsan_halts.Z.DeflateState.set_strm s (s5_rb_strm (ubsan_halts.Z.DeflateState.ds_strm s)
    (ubsan_halts.Z.DeflateState.ds_wrap s) len out))
    (RtDeflate14.setD_strm
       (RtDeflate14.setZ_out (RtDeflate14.zs_out z ++ outR)
         (RtDeflate14.setZ_totalin (RtDeflate14.zs_totalin z + len)
           (RtDeflate14.setZ_adler (if Z.eqb (RtDeflate14.d_wrap t) 1
                           then Checksum.adler32_z (RtDeflate14.zs_adler z) false dat
                           else if Z.eqb (RtDeflate14.d_wrap t) 2
                           then Checksum.crc32_z_at (RtDeflate14.zs_adler z) 0 dat
                           else RtDeflate14.zs_adler z)
             (RtDeflate14.setZ_done (RtDeflate14.zs_done z ++ dat)
               (RtDeflate14.setZ_in (skipn (Z.to_nat len) (RtDeflate14.zs_in z)) z))))) t)
    pre_out pre_in
  /\ dat = arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
    (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) len.
Proof.
  intros s t po pi len out outR Hst Hrb Hw Hlen Hout dat z.
  unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & Hfit & Hby & Hin & Hdone & Hzo & Hao & Hti & Hto & Had & Hdt).
  destruct Hrb as (Hwr & Hti0 & Hti64).
  fold z in Hti0, Hti64, Hin, Hdone, Hzo, Hao, Hti, Hto, Had, Hdt, Hout.
  set (st := ubsan_halts.Z.DeflateState.ds_strm s) in *.
  assert (Hzl : Chunk.zlen (RtDeflate14.zs_in z) = ubsan_halts.Z.DeflateState.cs_avail_in st)
    by (subst z; rewrite <- Hin; apply m_zlen_slice; lia).
  assert (Hdat : dat = arr_slice (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st)
    len).
  { subst dat z. rewrite <- Hin. rewrite <- slice_firstn by lia.
    apply m_map_u8_bytes, m_slice_bytes; [exact Hby | lia | lia]. }
  split; [|exact Hdat].
  assert (Hbytes : bytes (arr_slice (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st)
    len))
    by (apply m_slice_bytes; [exact Hby | lia | lia]).
  destruct (m_s5_rb_strm_fields st (ubsan_halts.Z.DeflateState.ds_wrap s) len out)
    as (HA1 & HA2 & HA3 & HA4 & HA5 & HA6 & HA7 & HA8 & HA9).
  assert (HAd : ubsan_halts.Z.DeflateState.cs_adler (s5_rb_strm st (ubsan_halts.Z.DeflateState.ds_wrap s) len out)
                = (if Z.eqb (RtDeflate14.d_wrap t) 1
                   then Checksum.adler32_z (RtDeflate14.zs_adler z) false dat
                   else if Z.eqb (RtDeflate14.d_wrap t) 2
                   then Checksum.crc32_z_at (RtDeflate14.zs_adler z) 0 dat
                   else RtDeflate14.zs_adler z)).
  { rewrite HA9, Hw. destruct Hwr as [W|[W|W]]; rewrite W; cbn [Z.eqb Pos.eqb].
    - symmetry. exact Had.
    - rewrite Hdat, Had. apply br_adler32_upd. exact Hbytes.
    - rewrite Hdat, Had. apply BrCrc.br_crc32_upd. exact Hbytes. }
  unfold strm_rel. cbv zeta.
  autorewrite with s5f_strm.
  cbn [RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.setZ_out RtDeflate14.setZ_totalin RtDeflate14.setZ_adler
    RtDeflate14.setZ_done RtDeflate14.setZ_in
       RtDeflate14.zs_in RtDeflate14.zs_done RtDeflate14.zs_out RtDeflate14.zs_availout RtDeflate14.zs_totalin
         RtDeflate14.zs_totalout RtDeflate14.zs_adler
       RtDeflate14.zs_datatype].
  fold z.
  unfold ubsan_halts.Z.DeflateState.cs_output.
  rewrite HA1, HA2, HA3, HA4, HA5, HA6, HA7, HA8, HAd.
  rewrite wrap64_id by (rewrite <- Hti; mpow; lia).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hby|].
  split; [rewrite <- Hin; rewrite <- slice_skipn by lia; f_equal; lia|].
  split; [rewrite Hdone, Hdat, <- app_assoc; f_equal; apply m_slice_app; lia|].
  split.
  { rewrite Hout. unfold ubsan_halts.Z.DeflateState.cs_output. rewrite !rev_append_rev, !app_nil_r, rev_app_distr,
    rev_involutive.
    rewrite app_assoc. reflexivity. }
  split; [exact Hao|]. split; [rewrite Hti; reflexivity|]. split; [exact Hto|].
  split; [reflexivity|exact Hdt].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The pairs                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma m_rb_rb_ok : forall t size,
  rb_ok t -> 0 <= size ->
  rb_ok (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t))) t).
Proof.
  intros t size (Hw & H0 & H64) Hsz.
  destruct (Z.eq_dec (Z.min size (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)))) 0) as [E|E].
  - rewrite m_rt_read_buf_zero by exact E. cbn [snd]. exact (conj Hw (conj H0 H64)).
  - rewrite m_rt_read_buf_eq by exact E. cbn [snd]. unfold rb_ok.
    cbn [RtDeflate14.d_strm RtDeflate14.d_wrap RtDeflate14.setD_strm RtDeflate14.setZ_totalin RtDeflate14.setZ_adler
      RtDeflate14.setZ_done RtDeflate14.setZ_in
         RtDeflate14.zs_in RtDeflate14.zs_totalin].
    assert (Hz : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
    assert (Hk : Chunk.zlen (skipn (Z.to_nat (Z.min size (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)))))
                                   (RtDeflate14.zs_in (RtDeflate14.d_strm t)))
                 = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Z.min size (Chunk.zlen (RtDeflate14.zs_in
                   (RtDeflate14.d_strm t)))).
    { unfold Chunk.zlen. rewrite length_skipn. lia. }
    rewrite Hk. split; [exact Hw|]. mpow; lia.
Qed.

Theorem m_read_buf_window : forall s t pre_out pre_in off size,
  dst_rel s t pre_out pre_in -> rb_ok t -> 0 <= size -> 0 <= off ->
  off + Z.min size (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) <= RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t) ->
  snd (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size)
    = Chunk.zlen (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
  /\ dst_rel (fst (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size))
       (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
          (RtDeflate14.setD_ls (RtDeflate14.setL_window
                         (RtDeflate14.win_blit (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size
                           (RtDeflate14.d_strm t))) off
                                      (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                         (RtDeflate14.d_ls t)) t))
       pre_out pre_in
  /\ rb_ok (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t))) t).
Proof.
  intros s t po pi off size Hrel Hrb Hsz Hoff Hfit.
  split; [|split]; [| |apply m_rb_rb_ok; assumption].
  all: destruct Hrel as (Hg & Hl & Hbw & Hsy & Htr & Hst).
  all: pose proof Hst as Hst'; unfold strm_rel in Hst'; cbv zeta in Hst';
       destruct Hst' as (Hni & Hai & Hfitin & Hby & Hin & _).
  all: assert (Hzl : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) = ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))
         by (rewrite <- Hin; apply m_zlen_slice; lia).
  all: rewrite Hzl in *.
  all: assert (Hw : ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t) by (unfold geom_rel in Hg; cbv zeta in
    Hg; tauto).
  all: destruct (Z.eq_dec (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    0) as [E|E].
  - rewrite m_s5_read_buf_zero by exact E. rewrite m_rt_read_buf_zero by (rewrite Hzl; exact E).
    reflexivity.
  - rewrite m_s5_read_buf_window_eq by exact E. rewrite m_rt_read_buf_eq by (rewrite Hzl; exact E).
    cbn [fst snd]. rewrite Hzl. unfold Chunk.zlen. rewrite length_map, length_firstn.
    unfold Chunk.zlen in Hzl. lia.
  - rewrite m_s5_read_buf_zero by exact E. rewrite m_rt_read_buf_zero by (rewrite Hzl; exact E).
    cbn [fst snd].
    (* RT reads the same window through [win_blit [] off] *)
    unfold dst_rel. split; [exact Hg|]. split; [|split; [exact Hbw|split; [exact Hsy|split; [exact Htr|exact Hst]]]].
    unfold lz_rel in *. cbv zeta in *.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setD_strm RtDeflate14.setL_window RtDeflate14.ls_window
      RtDeflate14.ls_prev RtDeflate14.ls_head RtDeflate14.ls_insh
         RtDeflate14.ls_blockstart RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail
           RtDeflate14.ls_strstart RtDeflate14.ls_matchstart
         RtDeflate14.ls_lookahead RtDeflate14.ls_prevlen RtDeflate14.ls_insert RtDeflate14.ls_highwater
           RtDeflate14.ls_windowsize].
    destruct Hl as (H1 & H2 & H3 & H4 & Hrest).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|exact Hrest].
    intros i Hi. rewrite H4 by exact Hi. unfold RtDeflate14.win_blit. cbv zeta.
    change (Chunk.zlen []) with 0. rewrite Z.add_0_r.
    destruct (Z.leb off i && Z.ltb i off) eqn:Ei; [|reflexivity].
    apply andb_prop in Ei as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb. lia.
  - rewrite m_s5_read_buf_window_eq by exact E.
    pose proof (m_rt_read_buf_eq (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)) as ER. cbv zeta in ER.
    rewrite Hzl in ER. rewrite ER by exact E. clear ER.
    cbn [fst snd].
    set (len := Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) in *.
    assert (Hlen : 0 < len <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) by (subst
      len; lia).
    destruct (m_rb_strm_rel s t po pi len [] [] Hst Hrb Hw Hlen) as [Hst2 Hdat].
    { rewrite !app_nil_r. unfold strm_rel in Hst; cbv zeta in Hst; tauto. }
    cbv zeta in Hst2, Hdat.
    rewrite app_nil_r in Hst2.
    set (dat := map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in (RtDeflate14.d_strm t)))) in *.
    unfold dst_rel. split; [exact Hg|]. split; [|split; [exact Hbw|split; [exact Hsy|split; [exact Htr|]]]].
    + unfold lz_rel in *. cbv zeta in *.
      autorewrite with s5f_strm s5f_window.
      cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setD_strm RtDeflate14.setL_window RtDeflate14.ls_window
        RtDeflate14.ls_prev RtDeflate14.ls_head RtDeflate14.ls_insh
           RtDeflate14.ls_blockstart RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail
             RtDeflate14.ls_strstart RtDeflate14.ls_matchstart
           RtDeflate14.ls_lookahead RtDeflate14.ls_prevlen RtDeflate14.ls_insert RtDeflate14.ls_highwater
             RtDeflate14.ls_windowsize].
      destruct Hl as (H1 & H2 & H3 & H4 & Hrest).
      split; [rewrite arr_len_upd; exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|exact Hrest].
      intros i Hi. rewrite (arr_get_upd _ _ _ _ 0). unfold RtDeflate14.win_blit. cbv zeta.
      rewrite <- Hdat.
      assert (Hdl : zlength dat = len).
      { subst dat. unfold zlength. rewrite length_map, length_firstn. unfold Chunk.zlen in Hzl. lia. }
      change Chunk.zlen with (@zlength Z). rewrite Hdl.
      unfold arr_inb. rewrite H1.
      destruct (Z.leb_spec off i); destruct (Z.ltb_spec i (off + len));
        destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)));
        cbn [andb]; try lia; try (apply H4; exact Hi).
      unfold Base.zlist. reflexivity.
    + (* sym_rel, bw_rel, tree_rel above are about untouched fields; the stream: *)
      exact Hst2.
Qed.

Theorem m_read_buf_next_out : forall s t pre_out pre_in size,
  dst_rel s t pre_out pre_in -> rb_ok t -> 0 <= size ->
  snd (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size)
    = Chunk.zlen (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
  /\ dst_rel (fst (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size))
       (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap
         t) size (RtDeflate14.d_strm t)))
                                   ++ fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
                                  (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))) t)
       pre_out pre_in
  /\ rb_ok (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t))) t).
Proof.
  intros s t po pi size Hrel Hrb Hsz.
  split; [|split]; [| |apply m_rb_rb_ok; assumption].
  all: destruct Hrel as (Hg & Hl & Hbw & Hsy & Htr & Hst).
  all: pose proof Hst as Hst'; unfold strm_rel in Hst'; cbv zeta in Hst';
       destruct Hst' as (Hni & Hai & Hfitin & Hby & Hin & Hdone & Hzo & _).
  all: assert (Hzl : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) = ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))
         by (rewrite <- Hin; apply m_zlen_slice; lia).
  all: assert (Hw : ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t) by (unfold geom_rel in Hg; cbv zeta in
    Hg; tauto).
  all: destruct (Z.eq_dec (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    0) as [E|E].
  - rewrite m_s5_read_buf_zero by exact E. rewrite m_rt_read_buf_zero by (rewrite Hzl; exact E).
    reflexivity.
  - rewrite m_s5_read_buf_next_out_eq by exact E. rewrite m_rt_read_buf_eq by (rewrite Hzl; exact E).
    cbn [fst snd]. rewrite Hzl. unfold Chunk.zlen. rewrite length_map, length_firstn.
    unfold Chunk.zlen in Hzl. lia.
  - rewrite m_s5_read_buf_zero by exact E. rewrite m_rt_read_buf_zero by (rewrite Hzl; exact E).
    cbn [fst snd]. rewrite app_nil_r.
    replace (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t)) (RtDeflate14.d_strm
      t)) t) with t
      by (destruct t as [? ? ? ? ? ? []]; reflexivity).
    exact (conj Hg (conj Hl (conj Hbw (conj Hsy (conj Htr Hst))))).
  - rewrite m_s5_read_buf_next_out_eq by exact E.
    pose proof (m_rt_read_buf_eq (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)) as ER. cbv zeta in ER.
    rewrite Hzl in ER. rewrite ER by exact E. clear ER.
    cbn [fst snd].
    set (len := Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) in *.
    assert (Hlen : 0 < len <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) by (subst
      len; lia).
    set (dat := map Base.u8 (firstn (Z.to_nat len) (RtDeflate14.zs_in (RtDeflate14.d_strm t)))) in *.
    assert (Hdat : dat = arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
      (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) len).
    { subst dat. rewrite <- Hin. rewrite <- slice_firstn by lia.
      apply m_map_u8_bytes, m_slice_bytes; [exact Hby | lia | lia]. }
    destruct (m_rb_strm_rel s t po pi len
                (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) len) dat
                Hst Hrb Hw Hlen) as [Hst2 _].
    { rewrite Hzo, Hdat, <- app_assoc. reflexivity. }
    cbv zeta in Hst2. fold dat in Hst2.
    unfold dst_rel. split; [exact Hg|]. split; [exact Hl|]. split; [exact Hbw|].
    split; [exact Hsy|]. split; [exact Htr|].
    cbn [RtDeflate14.zs_out RtDeflate14.setZ_totalin RtDeflate14.setZ_adler RtDeflate14.setZ_done RtDeflate14.setZ_in].
    exact Hst2.
Qed.

(** Group D's emission fields are untouched (the stream's output side is). *)
Lemma m_rb_em_view_window : forall s off size,
  DEmitDefs.em_view (fst (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size)) =
    DEmitDefs.em_view s.
Proof.
  intros s off size.
  destruct (Z.eq_dec (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) 0) as
    [E|E].
  - rewrite m_s5_read_buf_zero by exact E. reflexivity.
  - rewrite m_s5_read_buf_window_eq by exact E. cbn [fst].
    destruct (m_s5_rb_strm_fields (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s)
                (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) []) as (_ &
                  _ & _ & _ & H5 & _ & H7 & H8 & _).
    unfold DEmitDefs.em_view. autorewrite with s5f_strm s5f_window. rewrite H5, H7, H8. reflexivity.
Qed.

Lemma m_rb_em_view_next_out : forall s size,
  DEmitDefs.em_view (fst (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size)) =
    DEmitDefs.em_view s.
Proof.
  intros s size.
  destruct (Z.eq_dec (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) 0) as
    [E|E].
  - rewrite m_s5_read_buf_zero by exact E. reflexivity.
  - rewrite m_s5_read_buf_next_out_eq by exact E. cbn [fst].
    destruct (m_s5_rb_strm_fields (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s)
                (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)))
                (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))
                           (Z.min size (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
                             s)))))
      as (_ & _ & _ & _ & H5 & _ & H7 & H8 & _).
    unfold DEmitDefs.em_view. autorewrite with s5f_strm. rewrite H5, H7, H8. reflexivity.
Qed.
