(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MEntry28 — c2_eq piece (a) (              ,           ; r2             the B4 bullet follows
    live MEntry m_rt_call_inv, whose mt_inv gained the blk_ok conjunct). NEW.

    MEntry's D1 (the deflate entry, S5 against RT, every level 0-9) at inputs up to 2^28 bytes, compress2's
    memory-mode cap.  MEntry's own bound (1048573) is read only by mt_inlen (done + in < 2^32) and rb_ok
    (totalin + in < 2^64); both hold below 2^28.  The proofs are MEntry's [m_rt_call_inv] / [m_entry] with the
    constant 268435456. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.HarnessCompress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IProbe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MReadBuf Core.Bridge.DMatch.MEntry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma m_rt_call_inv28 : forall level data, 0 <= level <= 9 ->
  zlength data <= 268435456 -> Forall (fun b => 0 <= b < 256) data ->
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
  - left; reflexivity.
  - unfold rb_ok. cbn [RtDeflate14.d_wrap RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.deflate_reset
    RtDeflate14.setZ_availout RtDeflate14.setZ_in
                       RtDeflate14.zs_in RtDeflate14.zs_totalin].
    rewrite Hz. split; [right; left; reflexivity|]. mpow. lia.
  - intros i _. unfold Base.zzero, Base.zconst. lia.
  - left; reflexivity.
  - unfold Chunk.MIN_MATCH. lia.
  - lia.
  - lia.
  - exists 0. split; [lia|]. split; [reflexivity|]. lia.
  - (* B4 (live MEntry 5765a6f3): the entry's block is empty; the call's input is data *)
    split; [apply blk_ok_flushed; [reflexivity | cbn; mgeom; lia | cbn; lia]|].
    try rewrite Hz. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
  - lia.
  - change (cf_strat 0). unfold cf_strat, PngModel.Trees.Z_FIXED. lia.
Qed.

Theorem m_entry28 : forall level data,
  0 <= level <= 9 -> Forall (fun b => 0 <= b < 256) data -> zlength data <= 268435456 ->
  exists t, IProbe.rt_entry level data = Some t
         /\ dst_rel (IProbe.s5_entry level data) t [] []
         /\ RtDeflate14.defl_wf t /\ mt_inv t.
Proof.
  intros level data Hl Hb Hn.
  exists (rt_call level data).
  split; [apply m_rt_entry, Hl|].
  split; [|split; [apply m_rt_call_wf, Hl | apply m_rt_call_inv28; assumption]].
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
