(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallHG — J2-M4 (b) at wrap 2: the gzip header between calls, with symbols pending
      (            ,           )

    g-residue's [DGzHeader.pair_gzip_header] (J2-G2) needs [sym_next = 0], as DZHeader's zlib pair does.  IRelCallH
    replaced that side condition for the zlib header by "the queue stays below the symbol area"; this file does the
    same for the gzip header: G2's chain with [hrel_g] / [dst_rel_bw4_g] in place of [hrel] / [dst_rel_bw4], plus the
    [em_core_b] side (the crc reset, the ten header bytes, BUSY_STATE), whatever [sym_next] is.  DGzHeader is not
    edited. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC
  Core.Bridge.IRelCallE Core.Bridge.IRelCallH Core.Bridge.IRelCallF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DGzHeader.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. The relation side *)

Lemma hrel_g_put_byte : forall s0 ts0 s ts k c c', 0 <= k ->
  hrel_g s0 ts0 s ts (k + 1) -> Base.u8 c = Base.u8 c' ->
  hrel_g s0 ts0 (ubsan_halts.Z.DeflateState.put_byte s c) (RtDeflate14.put_byte c' ts) k.
Proof.
  intros s0 ts0 s ts k c c' Hk [H Hl] E. split; [exact (hrel_put_byte s0 ts0 s ts k c c' Hk H E)|].
  unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. lia.
Qed.

(** [DGzHeader.pair_gzhdr_st] without [sym_next = 0]. *)
Lemma pair_gzhdr_st_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 12 -> ubsan_halts.Z.DeflateState.ds_pending s + 12 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> fp_ok s ->
  dst_rel (ubsan_halts.Z.DeflateSafe.gzhdr_st s) (RtDeflate14.gzip_header t) pre_out pre_in
  /\ room (ubsan_halts.Z.DeflateSafe.gzhdr_st s) 2 /\ fp_ok (ubsan_halts.Z.DeflateSafe.gzhdr_st s).
Proof.
  intros s t pre_out pre_in Hrel Hroom Hl Hok.
  pose proof Hrel as (Hg & _ & _ & _ & _ & _).
  destruct Hg as (Glv & Gst & _).
  unfold ubsan_halts.Z.DeflateSafe.gzhdr_st, RtDeflate14.gzip_header. cbv zeta.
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
  assert (Hra : room sa 12) by (apply room_adler; exact Hroom).
  assert (Hoka : fp_ok sa) by (apply fp_ok_adler; exact Hok).
  assert (Hla : ubsan_halts.Z.DeflateState.ds_pending sa + 12 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize sa) by exact
    Hl.
  match goal with |- context [RtDeflate14.setD_status _ (RtDeflate14.setD_ts ?X ta)] =>
    assert (HR : hrel_g sa (RtDeflate14.d_ts ta) (ubsan_halts.Z.DeflateState.put_byte
      (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
      (ubsan_halts.Z.DeflateState.put_byte
                   (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                     (ubsan_halts.Z.DeflateState.put_byte sa 31) 139) 8) 0) 0) 0) 0) 0)
                   (if Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 9 then 2
                    else if Z.leb Z_HUFFMAN_ONLY (Chunk.dg_strategy (RtDeflate14.d_cfg t)) || Z.ltb (Chunk.dg_level
                      (RtDeflate14.d_cfg t)) 2
                         then 4 else 0)) ubsan_halts.Z.DeflateState.OS_CODE) X 2);
    [| revert HR; generalize X as TS; intros TS HR] end.
  { do 10 (apply hrel_g_put_byte; [lia| |reflexivity]).
    apply hrel_g_start; [exact (proj1 (proj2 (proj2 Ha))) | exact Hra | exact Hla]. }
  destruct HR as ((F & T & B & R) & Hl2).
  assert (Hq : ubsan_halts.Z.DeflateState.ds_pending_out sa + ubsan_halts.Z.DeflateState.ds_pending
    (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
    (ubsan_halts.Z.DeflateState.put_byte
                 (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                   (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte
                   (ubsan_halts.Z.DeflateState.put_byte (ubsan_halts.Z.DeflateState.put_byte sa 31) 139) 8) 0) 0) 0)
                 0) 0)
                 (if Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 9 then 2
                  else if Z.leb Z_HUFFMAN_ONLY (Chunk.dg_strategy (RtDeflate14.d_cfg t)) || Z.ltb (Chunk.dg_level
                    (RtDeflate14.d_cfg t)) 2
                       then 4 else 0)) ubsan_halts.Z.DeflateState.OS_CODE) <= ubsan_halts.Z.DeflateState.ds_lit_bufsize
                         sa).
  { destruct R as (Hpo & _). destruct (bw4_proj _ _ F) as (Epo & _). rewrite <- Epo, Hpo. lia. }
  pose proof (dst_rel_bw4_g _ _ _ _ _ _ Ha Hq F T B) as H1.
  pose proof (fp_ok_bw4 _ _ F Hoka) as Hok1.
  split; [apply dst_rel_status; exact H1|].
  unfold room, fp_ok in *. autorewrite with s5f_status.
  split; [exact R | exact Hok1].
Qed.

(** ** 2. The em_core_b side *)

Lemma em_core_b_gzhdr_g : forall s, em_inv s -> em_core_b (ubsan_halts.Z.DeflateSafe.gzhdr_st s).
Proof.
  intros s He. pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo. pose proof (ec_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of s He) as B0.
  unfold ubsan_halts.Z.DeflateSafe.gzhdr_st. cbv zeta.
  apply em_core_b_set_status.
  pose proof (em_core_b_set_adler s ubsan_halts.Z.DeflateLz.crc32_init B0) as Ba.
  set (sa := ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_adler
    (ubsan_halts.Z.DeflateState.ds_strm s) ubsan_halts.Z.DeflateLz.crc32_init)) in *.
  assert (Pa : ubsan_halts.Z.DeflateState.ds_pending_out sa = 0) by exact Hpo.
  assert (Ra : ubsan_halts.Z.DeflateState.ds_pending sa = 0 /\ 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize sa) by
    (split; [exact Hp | change (2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s); lia]).
  destruct Ra as (Ra1 & Ra2).
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte sa ?c] =>
    destruct (pb_step sa c 9 ltac:(lia) Ba Pa ltac:(lia)) as (B1 & P1 & R1); set (u1 :=
      ubsan_halts.Z.DeflateState.put_byte sa c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u1 ?c] =>
    destruct (pb_step u1 c 8 ltac:(lia) B1 P1 ltac:(lia)) as (B2 & P2 & R2); set (u2 :=
      ubsan_halts.Z.DeflateState.put_byte u1 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u2 ?c] =>
    destruct (pb_step u2 c 7 ltac:(lia) B2 P2 ltac:(lia)) as (B3 & P3 & R3); set (u3 :=
      ubsan_halts.Z.DeflateState.put_byte u2 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u3 ?c] =>
    destruct (pb_step u3 c 6 ltac:(lia) B3 P3 ltac:(lia)) as (B4 & P4 & R4); set (u4 :=
      ubsan_halts.Z.DeflateState.put_byte u3 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u4 ?c] =>
    destruct (pb_step u4 c 5 ltac:(lia) B4 P4 ltac:(lia)) as (B5 & P5 & R5); set (u5 :=
      ubsan_halts.Z.DeflateState.put_byte u4 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u5 ?c] =>
    destruct (pb_step u5 c 4 ltac:(lia) B5 P5 ltac:(lia)) as (B6 & P6 & R6); set (u6 :=
      ubsan_halts.Z.DeflateState.put_byte u5 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u6 ?c] =>
    destruct (pb_step u6 c 3 ltac:(lia) B6 P6 ltac:(lia)) as (B7 & P7 & R7); set (u7 :=
      ubsan_halts.Z.DeflateState.put_byte u6 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u7 ?c] =>
    destruct (pb_step u7 c 2 ltac:(lia) B7 P7 ltac:(lia)) as (B8 & P8 & R8); set (u8 :=
      ubsan_halts.Z.DeflateState.put_byte u7 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u8 ?c] =>
    destruct (pb_step u8 c 1 ltac:(lia) B8 P8 ltac:(lia)) as (B9 & P9 & R9); set (u9 :=
      ubsan_halts.Z.DeflateState.put_byte u8 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u9 ?c] =>
    destruct (pb_step u9 c 0 ltac:(lia) B9 P9 ltac:(lia)) as (B10 & _ & _) end.
  exact B10.
Qed.

(** ** 3. The pair *)

(** [DGzHeader.pair_gzip_header] from [em_inv] (an empty queue), whatever [sym_next] is; the result is in
    [em_core_b]. *)
Theorem pair_gzip_header_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv s ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.gzip_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)).
Proof.
  intros s t pre_out pre_in Hrel He. cbv zeta.
  pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo.
  pose proof (ec_pbl _ Hc) as Hpbl. pose proof (ec_lbs _ Hc) as Hlbs.
  destruct (em_core_b_facts s (em_core_b_of s He)) as (_ & Hok & _).
  destruct (pair_gzhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) ltac:(lia) Hok)
    as (H1 & Hr1 & Hok1).
  pose proof (em_core_b_gzhdr_g s He) as B1.
  destruct (em_core_b_facts _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b_fp _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_gzip_header_eq. cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (em_core_b_set_last_flush _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.
(** ** 2. The em_core_b_w side *)

Lemma em_core_b_gzhdr_g_g : forall s, em_inv_w s -> em_core_b_w (ubsan_halts.Z.DeflateSafe.gzhdr_st s).
Proof.
  intros s He. pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of_g s He) as B0.
  unfold ubsan_halts.Z.DeflateSafe.gzhdr_st. cbv zeta.
  apply em_core_b_set_status_g.
  pose proof (em_core_b_set_adler_g s ubsan_halts.Z.DeflateLz.crc32_init B0) as Ba.
  set (sa := ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_adler
    (ubsan_halts.Z.DeflateState.ds_strm s) ubsan_halts.Z.DeflateLz.crc32_init)) in *.
  assert (Pa : ubsan_halts.Z.DeflateState.ds_pending_out sa = 0) by exact Hpo.
  assert (Ra : ubsan_halts.Z.DeflateState.ds_pending sa = 0 /\ 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize sa) by
    (split; [exact Hp | change (128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s); lia]).
  destruct Ra as (Ra1 & Ra2).
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte sa ?c] =>
    destruct (pb_step_g sa c 9 ltac:(lia) Ba Pa ltac:(lia)) as (B1 & P1 & R1); set (u1 :=
      ubsan_halts.Z.DeflateState.put_byte sa c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u1 ?c] =>
    destruct (pb_step_g u1 c 8 ltac:(lia) B1 P1 ltac:(lia)) as (B2 & P2 & R2); set (u2 :=
      ubsan_halts.Z.DeflateState.put_byte u1 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u2 ?c] =>
    destruct (pb_step_g u2 c 7 ltac:(lia) B2 P2 ltac:(lia)) as (B3 & P3 & R3); set (u3 :=
      ubsan_halts.Z.DeflateState.put_byte u2 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u3 ?c] =>
    destruct (pb_step_g u3 c 6 ltac:(lia) B3 P3 ltac:(lia)) as (B4 & P4 & R4); set (u4 :=
      ubsan_halts.Z.DeflateState.put_byte u3 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u4 ?c] =>
    destruct (pb_step_g u4 c 5 ltac:(lia) B4 P4 ltac:(lia)) as (B5 & P5 & R5); set (u5 :=
      ubsan_halts.Z.DeflateState.put_byte u4 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u5 ?c] =>
    destruct (pb_step_g u5 c 4 ltac:(lia) B5 P5 ltac:(lia)) as (B6 & P6 & R6); set (u6 :=
      ubsan_halts.Z.DeflateState.put_byte u5 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u6 ?c] =>
    destruct (pb_step_g u6 c 3 ltac:(lia) B6 P6 ltac:(lia)) as (B7 & P7 & R7); set (u7 :=
      ubsan_halts.Z.DeflateState.put_byte u6 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u7 ?c] =>
    destruct (pb_step_g u7 c 2 ltac:(lia) B7 P7 ltac:(lia)) as (B8 & P8 & R8); set (u8 :=
      ubsan_halts.Z.DeflateState.put_byte u7 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u8 ?c] =>
    destruct (pb_step_g u8 c 1 ltac:(lia) B8 P8 ltac:(lia)) as (B9 & P9 & R9); set (u9 :=
      ubsan_halts.Z.DeflateState.put_byte u8 c) in * end.
  match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u9 ?c] =>
    destruct (pb_step_g u9 c 0 ltac:(lia) B9 P9 ltac:(lia)) as (B10 & _ & _) end.
  exact B10.
Qed.
(** [DGzHeader.pair_gzip_header] from [em_inv_w] (an empty queue), whatever [sym_next] is; the result is in
    [em_core_b_w]. *)
Theorem pair_gzip_header_g_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv_w s ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.gzip_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)).
Proof.
  intros s t pre_out pre_in Hrel He. cbv zeta.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs.
  destruct (em_core_b_facts_g s (em_core_b_of_g s He)) as (_ & Hok & _).
  destruct (pair_gzhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) ltac:(lia) Hok)
    as (H1 & Hr1 & Hok1).
  pose proof (em_core_b_gzhdr_g_g s He) as B1.
  destruct (em_core_b_facts_g _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b_fp_g _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_gzip_header_eq. cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (em_core_b_set_last_flush_g _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.
