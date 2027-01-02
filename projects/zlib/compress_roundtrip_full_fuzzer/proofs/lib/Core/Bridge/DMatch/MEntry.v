(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MEntry — group M: pair D1 (deflateInit2 + reset, as the
    harness reaches it), for every level 0-9 and every input.

    Generalises [IProbe.deflate_entry_related] from one input to all inputs.
    The S5 state at the entry is [set_strm (dsC level) cs]: the five
    stream-free clusters of [dst_rel] read only fields of [dsC level], a
    closed term per level, so they are checked by computation once per
    level (as [IProbe] does).  The stream cluster depends on the input and is
    proved for all inputs.  RT's state is [deflate_reset (cf_geom level) 1]
    with the call installed ([m_rt_new]); [defl_wf] and [mt_inv] hold of it
    symbolically. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.HarnessCompress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IProbe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MReadBuf.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT's entry state, symbolically                                        *)
(* ------------------------------------------------------------------------- *)

Lemma m_zdefl_level : forall level, 0 <= level -> Chunk.zdefl_level level = level.
Proof. intros level H. unfold Chunk.zdefl_level. destruct (Z.eqb_spec level (-1)); lia. Qed.

Lemma m_rt_new : forall level, 0 <= level <= 9 ->
  RtDeflate14.defl_new level 8 15 8 0 = Some (RtDeflate14.deflate_reset (cf_geom level) 1).
Proof.
  intros level Hl. unfold RtDeflate14.defl_new, Chunk.defl_init2.
  rewrite m_zdefl_level by lia.
  change (Chunk.defl_wrap 15) with (Some (1, 15)). cbv beta iota.
  assert (Hok : Chunk.defl_args_ok level 8 15 8 0 1 = true).
  { unfold Chunk.defl_args_ok.
    rewrite (proj2 (Z.leb_le 0 level)) by lia. rewrite (proj2 (Z.leb_le level 9)) by lia.
    reflexivity. }
  rewrite Hok. reflexivity.
Qed.

Lemma m_cf_level : forall level, 0 <= level -> Chunk.dg_level (cf_geom level) = level.
Proof. intros level H. unfold cf_geom, Chunk.defl_geom_wrap. cbn [Chunk.dg_level]. apply m_zdefl_level, H. Qed.

Definition rt_call (level : Z) (data : list Z) : RtDeflate14.DSt :=
  let t0 := RtDeflate14.deflate_reset (cf_geom level) 1 in
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
                  (RtDeflate14.setZ_in data (RtDeflate14.d_strm t0))) t0.

Lemma m_rt_entry : forall level data, 0 <= level <= 9 ->
  IProbe.rt_entry level data = Some (rt_call level data).
Proof. intros level data Hl. unfold IProbe.rt_entry. rewrite m_rt_new by exact Hl. reflexivity. Qed.

Lemma m_rt_call_wf : forall level data, 0 <= level <= 9 -> RtDeflate14.defl_wf (rt_call level data).
Proof.
  intros level data Hl. unfold rt_call. cbv zeta.
  constructor; cbn [RtDeflate14.d_wrap RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_strm
    RtDeflate14.deflate_reset].
  - lia.
  - rewrite m_cf_level by lia. unfold cf_geom. f_equal; reflexivity.
  - unfold RtDeflate14.lm_init, RtDeflate14.clear_hash. cbn. mgeom. lia.
  - reflexivity.
  - unfold RtDeflate14.lm_init, RtDeflate14.clear_hash. cbn. mgeom. lia.
  - unfold cf_geom, Chunk.defl_geom_wrap. constructor; cbn; mclosed.
Qed.

Lemma m_rt_call_inv : forall level data, 0 <= level <= 9 ->
  zlength data <= 1048573 -> Forall (fun b => 0 <= b < 256) data ->
  mt_inv (rt_call level data).
Proof.
  intros level data Hl Hn Hb.
  assert (Hz : Chunk.zlen data = zlength data) by reflexivity.
  assert (Hz0 : 0 <= zlength data) by apply zlength_nonneg.
  pose proof (RiskIface.ms_init level (RtDeflate14.deflate_reset (cf_geom level) 1)
                (RtDeflate14.setZ_availout (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
                   (RtDeflate14.setZ_in data (RtDeflate14.d_strm (RtDeflate14.deflate_reset (cf_geom level) 1))))
                (m_rt_new level Hl)) as Hms.
  cbv zeta in Hms. destruct Hms as (Hms & Hfa & Hsl).
  unfold rt_call. cbv zeta.
  constructor; [| | | | exact Hms | intros _; exact Hfa | intros _; exact Hsl | ..];
    cbn [RtDeflate14.d_wrap RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.d_strm RtDeflate14.setD_strm
      RtDeflate14.deflate_reset
         RtDeflate14.setZ_availout RtDeflate14.setZ_in RtDeflate14.zs_in RtDeflate14.zs_done RtDeflate14.zs_totalin].
  all: unfold RtDeflate14.lm_init, RtDeflate14.clear_hash.
  all: cbn [RtDeflate14.setL_insh RtDeflate14.setL_matchavail RtDeflate14.setL_prevlen RtDeflate14.setL_matchlen
    RtDeflate14.setL_insert
            RtDeflate14.setL_lookahead RtDeflate14.setL_blockstart RtDeflate14.setL_strstart RtDeflate14.setL_head
              RtDeflate14.setL_windowsize
            RtDeflate14.ls_window RtDeflate14.ls_prev RtDeflate14.ls_head RtDeflate14.ls_insh RtDeflate14.ls_blockstart
              RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch
            RtDeflate14.ls_matchavail RtDeflate14.ls_strstart RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead
              RtDeflate14.ls_prevlen RtDeflate14.ls_insert
            RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].
  - rewrite m_cf_level; lia.
  - rewrite m_cf_level by lia. reflexivity.
  - left; reflexivity.   (* J2-G2: mt_wrap is wrap 1 or 2 *)
  - unfold rb_ok. cbn [RtDeflate14.d_wrap RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.deflate_reset
    RtDeflate14.setZ_availout RtDeflate14.setZ_in
                       RtDeflate14.zs_in RtDeflate14.zs_totalin].
    rewrite Hz. split; [right; left; reflexivity|]. mpow. lia.   (* J2-G2: rb_ok has wrap 2 too *)
  - intros i _. unfold Base.zzero, Base.zconst. lia.
  - left; reflexivity.
  - unfold Chunk.MIN_MATCH. lia.
  - lia.
  - lia.
  - exists 0. split; [lia|]. split; [reflexivity|]. lia.
  - (* B4: the entry's block is empty (block_start = strstart = 0, no symbol); the call's input is data *)
    split; [apply blk_ok_flushed; [reflexivity | cbn; mgeom; lia | cbn; lia]|].
    try rewrite Hz. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
  - lia.
  - change (cf_strat 0). unfold cf_strat, PngModel.Trees.Z_FIXED. lia.   (* J2: mt_strat, strategy 0 *)
Qed.

(* ------------------------------------------------------------------------- *)
(* 1s.  J2-S1 (            ): RT's entry state at any S1 strategy            *)
(* ------------------------------------------------------------------------- *)

Lemma m_rt_new_s : forall level st, 0 <= level <= 9 -> cf_strat st ->
  RtDeflate14.defl_new level 8 15 8 st = Some (RtDeflate14.deflate_reset (cf_geom_s 1 level st) 1).
Proof.
  intros level st Hl Hst. unfold RtDeflate14.defl_new, Chunk.defl_init2.
  rewrite m_zdefl_level by lia.
  change (Chunk.defl_wrap 15) with (Some (1, 15)). cbv beta iota.
  assert (Hok : Chunk.defl_args_ok level 8 15 8 st 1 = true).
  { unfold cf_strat, PngModel.Trees.Z_FIXED in Hst. unfold Chunk.defl_args_ok.
    rewrite (proj2 (Z.leb_le 0 level)) by lia. rewrite (proj2 (Z.leb_le level 9)) by lia.
    assert (E5 : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
    destruct E5 as [-> | [-> | [-> | [-> | ->]]]]; reflexivity. }
  rewrite Hok. reflexivity.
Qed.

Lemma m_cf_level_s : forall level st, 0 <= level -> Chunk.dg_level (cf_geom_s 1 level st) = level.
Proof. intros level st H. unfold cf_geom_s, Chunk.defl_geom_wrap. cbn [Chunk.dg_level]. apply m_zdefl_level, H. Qed.

Definition rt_call_s (level st : Z) (data : list Z) : RtDeflate14.DSt :=
  let t0 := RtDeflate14.deflate_reset (cf_geom_s 1 level st) 1 in
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
                  (RtDeflate14.setZ_in data (RtDeflate14.d_strm t0))) t0.

Lemma rt_call_s_0 : forall level data, rt_call_s level 0 data = rt_call level data.
Proof. reflexivity. Qed.

Lemma m_rt_call_inv_s : forall level st data, 0 <= level <= 9 -> cf_strat st ->
  zlength data <= 1048573 -> Forall (fun b => 0 <= b < 256) data ->
  mt_inv (rt_call_s level st data).
Proof.
  intros level st data Hl Hst Hn Hb.
  assert (Hz : Chunk.zlen data = zlength data) by reflexivity.
  assert (Hz0 : 0 <= zlength data) by apply zlength_nonneg.
  pose proof (RiskIface.ms_init_s level st (RtDeflate14.deflate_reset (cf_geom_s 1 level st) 1)
                (RtDeflate14.setZ_availout (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
                   (RtDeflate14.setZ_in data (RtDeflate14.d_strm (RtDeflate14.deflate_reset (cf_geom_s 1 level st) 1))))
                (m_rt_new_s level st Hl Hst)) as Hms.
  cbv zeta in Hms. destruct Hms as (Hms & Hfa & Hsl).
  unfold rt_call_s. cbv zeta.
  constructor; [| | | | exact Hms | intros _; exact Hfa | intros _; exact Hsl | ..];
    cbn [RtDeflate14.d_wrap RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.d_strm RtDeflate14.setD_strm
      RtDeflate14.deflate_reset
         RtDeflate14.setZ_availout RtDeflate14.setZ_in RtDeflate14.zs_in RtDeflate14.zs_done RtDeflate14.zs_totalin].
  all: unfold RtDeflate14.lm_init, RtDeflate14.clear_hash.
  all: cbn [RtDeflate14.setL_insh RtDeflate14.setL_matchavail RtDeflate14.setL_prevlen RtDeflate14.setL_matchlen
    RtDeflate14.setL_insert
            RtDeflate14.setL_lookahead RtDeflate14.setL_blockstart RtDeflate14.setL_strstart RtDeflate14.setL_head
              RtDeflate14.setL_windowsize
            RtDeflate14.ls_window RtDeflate14.ls_prev RtDeflate14.ls_head RtDeflate14.ls_insh RtDeflate14.ls_blockstart
              RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch
            RtDeflate14.ls_matchavail RtDeflate14.ls_strstart RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead
              RtDeflate14.ls_prevlen RtDeflate14.ls_insert
            RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].
  - rewrite m_cf_level_s; lia.
  - rewrite m_cf_level_s by lia. reflexivity.
  - left; reflexivity.   (* J2-G2: mt_wrap is wrap 1 or 2 *)
  - unfold rb_ok. cbn [RtDeflate14.d_wrap RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.deflate_reset
    RtDeflate14.setZ_availout RtDeflate14.setZ_in
                       RtDeflate14.zs_in RtDeflate14.zs_totalin].
    rewrite Hz. split; [right; left; reflexivity|]. mpow. lia.   (* J2-G2: rb_ok has wrap 2 too *)
  - intros i _. unfold Base.zzero, Base.zconst. lia.
  - left; reflexivity.
  - unfold Chunk.MIN_MATCH. lia.
  - lia.
  - lia.
  - exists 0. split; [lia|]. split; [reflexivity|]. lia.
  - (* B4: the entry's block is empty (block_start = strstart = 0, no symbol); the call's input is data *)
    split; [apply blk_ok_flushed; [reflexivity | cbn; mgeom; lia | cbn; lia]|].
    try rewrite Hz. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
  - lia.
  - unfold cf_geom_s, Chunk.defl_geom_wrap. cbn [Chunk.dg_strategy]. exact Hst.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The stream-free clusters, by computation per level                    *)
(* ------------------------------------------------------------------------- *)

Definition m_core_ok (level : Z) : bool :=
  let s0 := ubsan_halts.Z.HarnessCompress.dsC level in
  let t0 := RtDeflate14.deflate_reset (cf_geom level) 1 in
  geom_relb s0 t0 && lz_relb s0 t0 && bw_relb s0 (PngModel.Trees.ts_bw (RtDeflate14.d_ts t0)) && sym_relb s0 t0
  && tree_relb s0 t0
  && (RtDeflate14.zs_totalin (RtDeflate14.d_strm t0) =? ZIface.zs_total_in (ubsan_halts.Z.HarnessCompress.dzC level))
  && (RtDeflate14.zs_totalout (RtDeflate14.d_strm t0) =? ZIface.zs_total_out (ubsan_halts.Z.HarnessCompress.dzC level))
  && (RtDeflate14.zs_adler (RtDeflate14.d_strm t0) =? ZIface.zs_adler (ubsan_halts.Z.HarnessCompress.dzC level))
  && (RtDeflate14.zs_datatype (RtDeflate14.d_strm t0) =? ZIface.zs_data_type (ubsan_halts.Z.HarnessCompress.dzC level)).
(* the check at Qed then opens [m_core_ok] first, not the tests of a computed state *)
Local Strategy expand [m_core_ok].

(** One [vm_compute] per level (0.4 s each on the box).  Do not use
    [injection] on a list of [m_core_ok] values: it head-reduces each
    [m_core_ok l] lazily, which evaluates S5's deflateInit2 symbolically. *)
Lemma m_core_ok_level : forall level, 0 <= level <= 9 -> m_core_ok level = true.
Proof.
  intros level Hl.
  assert (Hc : level = 0 \/ level = 1 \/ level = 2 \/ level = 3 \/ level = 4 \/ level = 5
               \/ level = 6 \/ level = 7 \/ level = 8 \/ level = 9) by lia.
  destruct Hc as [->|[->|[->|[->|[->|[->|[->|[->|[->| -> ]]]]]]]]]; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The stream cluster, for every input                                   *)
(* ------------------------------------------------------------------------- *)

Lemma m_arr_get_of_list : forall l i, 0 <= i < zlength l ->
  arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd _ _ _ _ 0).
  unfold arr_inb. rewrite arr_len_make.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + zlength l)); destruct (Z.ltb_spec i (zlength l));
    cbn [andb]; try lia.
  rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma m_slice_of_list : forall l, arr_slice (arr_of_list l) 0 (zlength l) = l.
Proof.
  intros l. apply nth_ext with (d := 0) (d' := 0).
  - unfold arr_slice. rewrite arr_slice_nat_length. unfold zlength. lia.
  - intros k Hk. unfold arr_slice in *. rewrite arr_slice_nat_length in Hk.
    rewrite arr_slice_nat_nth by exact Hk. rewrite Z.add_0_l.
    rewrite m_arr_get_of_list by (unfold zlength in *; lia). f_equal. lia.
Qed.

Lemma m_entry_strm : forall level data,
  0 <= level <= 9 -> Forall (fun b => 0 <= b < 256) data ->
  m_core_ok level = true ->
  strm_rel (IProbe.s5_entry level data) (rt_call level data) [] [].
Proof.
  intros level data Hl Hb Hok.
  unfold m_core_ok in Hok. cbv zeta in Hok. relb_split Hok. relb_atoms.
  unfold strm_rel, IProbe.s5_entry, rt_call. cbv zeta.
  autorewrite with s5f_strm.
  cbn [ubsan_halts.Z.DeflateState.cstrm_of_call ubsan_halts.Z.DeflateState.cs_input
    ubsan_halts.Z.DeflateState.cs_next_in ubsan_halts.Z.DeflateState.cs_avail_in ubsan_halts.Z.DeflateState.cs_out_rev
    ubsan_halts.Z.DeflateState.cs_avail_out
       ubsan_halts.Z.DeflateState.cs_total_in ubsan_halts.Z.DeflateState.cs_total_out
         ubsan_halts.Z.DeflateState.cs_data_type ubsan_halts.Z.DeflateState.cs_adler
       ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm
       RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.setZ_availout RtDeflate14.setZ_in
       RtDeflate14.zs_in RtDeflate14.zs_done RtDeflate14.zs_out RtDeflate14.zs_availout RtDeflate14.zs_totalin
         RtDeflate14.zs_totalout RtDeflate14.zs_adler RtDeflate14.zs_datatype].
  assert (Hz0 : 0 <= zlength data) by apply zlength_nonneg.
  split; [lia|]. split; [exact Hz0|]. split; [rewrite arr_len_of_list; lia|].
  split.
  { intros i Hi. rewrite arr_len_of_list in Hi. rewrite m_arr_get_of_list by exact Hi.
    apply (Forall_nth (fun b => 0 <= b < 256) data); [exact Hb | unfold zlength in Hi; lia]. }
  split; [apply m_slice_of_list|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

(** The five stream-free clusters read no stream field (abstract states, so
    the conversion never touches a concrete [dsC level]). *)
Lemma m_geom_strm : forall s t cs z, geom_rel s t -> geom_rel (ubsan_halts.Z.DeflateState.set_strm s cs)
  (RtDeflate14.setD_strm z t).
Proof. intros s t cs z H. exact H. Qed.
Lemma m_lz_strm : forall s t cs z, lz_rel s t -> lz_rel (ubsan_halts.Z.DeflateState.set_strm s cs)
  (RtDeflate14.setD_strm z t).
Proof. intros s t cs z H. exact H. Qed.
Lemma m_bw_strm : forall s t cs z, bw_rel s (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) ->
  bw_rel (ubsan_halts.Z.DeflateState.set_strm s cs) (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.setD_strm z
    t))).
Proof. intros s t cs z H. exact H. Qed.
Lemma m_sym_strm : forall s t cs z, sym_rel s t -> sym_rel (ubsan_halts.Z.DeflateState.set_strm s cs)
  (RtDeflate14.setD_strm z t).
Proof. intros s t cs z H. exact H. Qed.
Lemma m_tree_strm : forall s t cs z, tree_rel s t -> tree_rel (ubsan_halts.Z.DeflateState.set_strm s cs)
  (RtDeflate14.setD_strm z t).
Proof. intros s t cs z H. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  D1                                                                    *)
(* ------------------------------------------------------------------------- *)

Theorem m_entry : forall level data,
  0 <= level <= 9 -> Forall (fun b => 0 <= b < 256) data -> zlength data <= 1048573 ->
  exists t, IProbe.rt_entry level data = Some t
         /\ dst_rel (IProbe.s5_entry level data) t [] []
         /\ RtDeflate14.defl_wf t /\ mt_inv t.
Proof.
  intros level data Hl Hb Hn.
  exists (rt_call level data).
  split; [apply m_rt_entry, Hl|].
  split; [|split; [apply m_rt_call_wf, Hl | apply m_rt_call_inv; assumption]].
  pose proof (m_core_ok_level level Hl) as Hok.
  pose proof (m_entry_strm level data Hl Hb Hok) as Hst.
  unfold m_core_ok in Hok. cbv zeta in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as ((((((((Hg & Hz) & Hw) & Hs) & Ht) & _) & _) & _) & _).
  apply geom_relb_sound in Hg. apply lz_relb_sound in Hz. apply bw_relb_sound in Hw.
  apply sym_relb_sound in Hs. apply tree_relb_sound in Ht.
  unfold dst_rel. revert Hst. unfold IProbe.s5_entry, rt_call. cbv zeta. intros Hst.
  split; [apply m_geom_strm; exact Hg|]. split; [apply m_lz_strm; exact Hz|].
  split; [apply m_bw_strm; exact Hw|]. split; [apply m_sym_strm; exact Hs|].
  split; [apply m_tree_strm; exact Ht|exact Hst].
Qed.
