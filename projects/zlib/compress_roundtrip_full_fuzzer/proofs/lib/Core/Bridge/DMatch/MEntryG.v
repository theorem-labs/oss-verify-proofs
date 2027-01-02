(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MEntryG — B5 (            ,           ): the deflate entry at EVERY harness geometry.

    [MEntryGz] relates gzio's entry (deflateInit2 at wrap 2, windowBits 15, memLevel 8) to RT's.  This file is the
    same entry at any wrap (0 raw, 1 zlib, 2 gzip), any window bits [w] and any memory level [m]:
    - S5: [RefDeflSafeI5b.dFg] at (wrap, w, m) over the malloc junk [G] ([dinitG]; already parametric);
    - RT: [deflate_reset (cf_geom_g wrap lv w m sg) wrap] with S5's junk installed ([rt_t0g]);
    - [dm_entry_g]: [dst_rel] at the entry, for every junk, level 0-9 and strategy;
    - [dm_entry_g_mt]: [mt_inv_g w m] at RT's entry ([DMatchDefsG]), at [geom_ok w m];
    - [dinitG_gz] / [rt_t0g_gz]: [MEntryGz]'s states are the case (2, 15, 8), by reflexivity.
    NEW; it Requires [MEntryGz] for its junk machinery and changes nothing there.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.BuildChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro Core.SwTally Core.ZRTreeFacts
  Core.ZRTreeState Core.RtGzJ Core.RtGzK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.BrCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntry
  Core.Bridge.DMatch.MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The two entry states                                                  *)
(* ------------------------------------------------------------------------- *)

Definition dinitG (G : N -> Z -> Z) (wrap w m lv sg : Z) : ubsan_halts.Z.DeflateState.deflate_state :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg 0%N 1%N 2%N 3%N 4%N (G 0%N)
    (G 1%N) (G 2%N) (G 3%N) (G 4%N)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.cs0g wrap w m lv sg 8.

Definition s5_callg (G : N -> Z -> Z) (wrap w m lv sg : Z) (inp : list Z) (ao : Z) : ubsan_halts.Z.DeflateState.cstrm :=
  ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall (map (fun v => v mod 256) inp) ao
    (ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm (dinitG G wrap w m lv sg)))).

Definition s5_entryg (G : N -> Z -> Z) (wrap w m lv sg : Z) (inp : list Z) (ao : Z) :
  ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm (dinitG G wrap w m lv sg) (s5_callg G wrap w m lv sg inp ao).

Definition rt_t0g (G : N -> Z -> Z) (wrap w m lv sg : Z) : RtDeflate14.DSt :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.setD_junkk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.jk_of (dinitG G wrap w m lv
    sg)) (RtDeflate14.deflate_reset (cf_geom_g wrap lv w m sg) wrap).

Definition rt_entryg (G : N -> Z -> Z) (wrap w m lv sg : Z) (inp : list Z) (ao : Z) : RtDeflate14.DSt :=
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout ao (RtDeflate14.setZ_in inp (RtDeflate14.d_strm (rt_t0g G wrap w m lv
    sg)))) (rt_t0g G wrap w m lv sg).

(** gzio's states are the case (2, 15, 8) *)
Lemma dinitG_gz : forall G lv sg, dinitG G 2 15 8 lv sg =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.dinitG2s G lv sg.
Proof. reflexivity. Qed.
Lemma rt_entryg_gz : forall G lv sg inp ao, rt_entryg G 2 15 8 lv sg inp ao =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.rt_gz_entrys G lv sg inp ao.
Proof. reflexivity. Qed.
Lemma s5_entryg_gz : forall G lv sg inp ao, s5_entryg G 2 15 8 lv sg inp ao =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.s5_gz_entrys G lv sg inp ao.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Sizes                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma shl1_pos : forall k, 0 <= k -> 1 <= Z.shiftl 1 k.
Proof.
  intros k Hk. rewrite Z.shiftl_1_l. pose proof (Z.pow_le_mono_r 2 0 k ltac:(lia) Hk). cbn in *. lia.
Qed.

Lemma shl1_w : forall w, 9 <= w <= 15 -> 512 <= Z.shiftl 1 w <= 32768.
Proof.
  intros w Hw. rewrite Z.shiftl_1_l.
  pose proof (Z.pow_le_mono_r 2 9 w ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 w 15 ltac:(lia) ltac:(lia)).
  change (2 ^ 9) with 512 in *. change (2 ^ 15) with 32768 in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The relations at the entry                                            *)
(* ------------------------------------------------------------------------- *)

Lemma g_cfg_eq : forall G wrap w m lv sg, 0 <= lv <= 9 ->
  ubsan_halts.Z.DeflateState.ds_good_match (dinitG G wrap w m lv sg) = Chunk.dg_good_match (cf_geom_g wrap lv w m sg)
  /\ ubsan_halts.Z.DeflateState.ds_max_lazy_match (dinitG G wrap w m lv sg) = Chunk.dg_max_lazy_match (cf_geom_g wrap lv
    w m sg)
  /\ ubsan_halts.Z.DeflateState.ds_nice_match (dinitG G wrap w m lv sg) = Chunk.dg_nice_match (cf_geom_g wrap lv w m sg)
  /\ ubsan_halts.Z.DeflateState.ds_max_chain_length (dinitG G wrap w m lv sg) = Chunk.dg_max_chain_length (cf_geom_g
    wrap lv w m sg).
Proof.
  intros G wrap w m lv sg Hl.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.gz_levels lv Hl) as [
    -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ] ] ] ] ];
    (split; [|split; [|split]]); reflexivity.
Qed.

Lemma g_geom_rel : forall G wrap w m lv sg inp ao, 0 <= lv <= 9 ->
  geom_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao).
Proof.
  intros G wrap w m lv sg inp ao Hl.
  destruct (g_cfg_eq G wrap w m lv sg Hl) as (C1 & C2 & C3 & C4).
  unfold geom_rel. cbv zeta.
  change (RtDeflate14.d_cfg (rt_entryg G wrap w m lv sg inp ao)) with (cf_geom_g wrap lv w m sg).
  unfold s5_entryg. autorewrite with s5f_strm.
  split; [cbn [ubsan_halts.Z.DeflateState.ds_level dinitG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; unfold cf_geom_g,
    Chunk.defl_geom_wrap; cbn [Chunk.dg_level];
          symmetry; apply MEntry.m_zdefl_level; lia|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  reflexivity.
Qed.

Lemma g_head_len : forall G wrap w m lv sg,
  arr_len (ubsan_halts.Z.DeflateState.ds_head (dinitG G wrap w m lv sg)) = Z.shiftl 1 (m + 7).
Proof.
  intros G wrap w m lv sg. cbn [ubsan_halts.Z.DeflateState.ds_head dinitG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg].
  rewrite arr_len_fill, arr_len_set. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_ush. rewrite arr_len_init.
    reflexivity.
Qed.

Lemma g_head0 : forall G wrap w m lv sg i, 0 <= i < Z.shiftl 1 (m + 7) ->
  arr_get (ubsan_halts.Z.DeflateState.ds_head (dinitG G wrap w m lv sg)) i = 0.
Proof. intros G wrap w m lv sg i Hi. unfold dinitG. apply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg_head0. exact Hi. Qed.

Lemma rt_g_head : forall G wrap w m lv sg inp ao i, 0 <= i < Z.shiftl 1 (m + 7) ->
  RtDeflate14.ls_head (RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao)) i = 0.
Proof.
  intros G wrap w m lv sg inp ao i Hi.
  change (RtDeflate14.ls_head (RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao)) i)
    with (if (0 <=? i) && (i <? Chunk.dg_hash_size (cf_geom_g wrap lv w m sg)) then RtDeflate14.NIL else Base.zzero i).
  change (Chunk.dg_hash_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 (m + 7)).
  replace ((0 <=? i) && (i <? Z.shiftl 1 (m + 7))) with true
    by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma g_lz_rel : forall G wrap w m lv sg inp ao,
  lz_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao).
Proof.
  intros G wrap w m lv sg inp ao.
  unfold lz_rel. cbv zeta.
  unfold s5_entryg. autorewrite with s5f_strm.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u32_range (G
    0%N) 164 0) as Rpm.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u32_range (G
    0%N) 176 0) as Rms.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [rewrite g_head_len; reflexivity|].
  split; [intros i _; reflexivity|].
  split; [intros i _; reflexivity|].
  split.
  { intros i Hi. change (ubsan_halts.Z.DeflateState.ds_hash_size (dinitG G wrap w m lv sg)) with (Z.shiftl 1 (m + 7)) in
    Hi.
    rewrite (g_head0 G wrap w m lv sg i Hi), (rt_g_head G wrap w m lv sg inp ao i Hi). reflexivity. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { change (ubsan_halts.Z.DeflateState.ds_prev_match (dinitG G wrap w m lv sg)) with (init_u32 (G 0%N) 164 0).
    change (RtDeflate14.ls_prevmatch (RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao))) with (init_u32 (G 0%N) 164
      0).
    symmetry. apply wrap32_id. exact Rpm. }
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { change (ubsan_halts.Z.DeflateState.ds_match_start (dinitG G wrap w m lv sg)) with (init_u32 (G 0%N) 176 0).
    change (RtDeflate14.ls_matchstart (RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao))) with (init_u32 (G 0%N) 176
      0).
    symmetry. apply wrap32_id. exact Rms. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; reflexivity.
Qed.

Lemma g_bw_rel : forall G wrap w m lv sg inp ao, 0 <= m ->
  bw_rel (s5_entryg G wrap w m lv sg inp ao) (PngModel.Trees.ts_bw (RtDeflate14.d_ts (rt_entryg G wrap w m lv sg inp
    ao))).
Proof.
  intros G wrap w m lv sg inp ao Hm. unfold bw_rel, pend_rel.
  unfold s5_entryg. autorewrite with s5f_strm.
  pose proof (shl1_pos (m + 6) ltac:(lia)) as P.
  split; [|split; reflexivity].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending_out dinitG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; lia|].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending dinitG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; lia|].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending_out ubsan_halts.Z.DeflateState.ds_pending
    ubsan_halts.Z.DeflateState.ds_pending_buf dinitG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg];
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes; rewrite
            arr_len_init; lia|].
  reflexivity.
Qed.

Lemma g_sym_rel : forall G wrap w m lv sg inp ao, 0 <= m ->
  sym_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao).
Proof.
  intros G wrap w m lv sg inp ao Hm. unfold sym_rel. cbv zeta.
  unfold s5_entryg. autorewrite with s5f_strm.
  pose proof (shl1_pos (m + 6) ltac:(lia)) as P.
  cbn [ubsan_halts.Z.DeflateState.ds_sym_next ubsan_halts.Z.DeflateState.ds_sym_end
    ubsan_halts.Z.DeflateState.ds_lit_bufsize ubsan_halts.Z.DeflateState.ds_pending_buf
    ubsan_halts.Z.DeflateState.ds_pending_out ubsan_halts.Z.DeflateState.ds_pending
       dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes. rewrite arr_len_init.
  split; [reflexivity|].
  split; [lia|].
  split; [intros i Hi; lia|].
  split; [lia|].
  intros H. lia.
Qed.

Local Ltac tsx :=
  cbn [RtDeflate14.d_ts RtDeflate14.setD_strm RtDeflate14.setD_ts RtDeflate14.setD_ls rt_entryg rt_t0g
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.setD_junkk
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.jk_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.jk_ts].

(** The trees: [MEntryGz.gz_tree_rel]'s proof never reads the geometry, so it carries verbatim. *)
Lemma g_tree_rel : forall G wrap w m lv sg inp ao,
  tree_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao).
Proof.
  intros G wrap w m lv sg inp ao. unfold tree_rel. cbv zeta.
  unfold s5_entryg. autorewrite with s5f_strm. tsx.
  set (S := dinitG G wrap w m lv sg).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.ts_of S)))
    PngModel.Trees.TK_L)
    with (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of 573
              (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl S)))
              PngModel.Trees.END_BLOCK 1).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.ts_of S)))
    PngModel.Trees.TK_D)
    with (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of 61
      (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl S))).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.ts_of S)))
    PngModel.Trees.TK_BL)
    with (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of 39
      (ubsan_halts.Z.DeflateState.ds_bl_tree_fc S) (ubsan_halts.Z.DeflateState.ds_bl_tree_dl S))).
  split.
  { intros i Hi. unfold ubsan_halts.Z.DeflateState.HEAP_SIZE in Hi.
    unfold PngModel.Trees.t_setfreq. cbn [PngModel.Trees.tr_fc]. unfold Base.zset. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of. rewrite
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tzf_fc. cbv beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.L_CODES)) with 286. unfold PngModel.Trees.END_BLOCK.
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      ubsan_halts.Z.DeflateState.END_BLOCK, ubsan_halts.Z.DeflateState.L_CODES.
    rewrite !arr_get_set.
    assert (Hinb : arr_inb (arr_fill (ubsan_halts.Z.DeflateState.arr_u16_of (G 0%N) 212 4 573) 0 286 0) 256 = true).
    { unfold arr_inb. rewrite arr_len_fill. unfold ubsan_halts.Z.DeflateState.arr_u16_of. rewrite arr_len_init.
      reflexivity. }
    rewrite Hinb.
    destruct (Z.eqb_spec i 256) as [->|Hne].
    - reflexivity.
    - rewrite (proj2 (Z.eqb_neq 256 i)) by lia. cbn [andb].
      symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.fill_tzf;
        [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { intros i Hi.
    change (PngModel.Trees.tr_dl (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat
      PngModel.Trees.L_CODES) 0
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of 573
                (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl S)))
                PngModel.Trees.END_BLOCK 1) i)
      with (PngModel.Trees.t_len (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat
        PngModel.Trees.L_CODES) 0
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of 573
                (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl S)))
                PngModel.Trees.END_BLOCK 1) i).
    rewrite BuildChain.dl_setfreq, ZRTreeFacts.tree_zero_freq_len.
    unfold PngModel.Trees.t_len,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of. cbn
      [PngModel.Trees.tr_dl].
    symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.nn_in_eq;
      [unfold ubsan_halts.Z.DeflateState.HEAP_SIZE in Hi; lia|].
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { intros i Hi. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tzf_fc. cbv beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.D_CODES)) with 30.
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      ubsan_halts.Z.DeflateState.D_CODES in *.
    symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.fill_tzf;
      [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { intros i Hi. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tzf_dl.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of. cbn
    [PngModel.Trees.tr_dl].
    symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.nn_in_eq;
      [unfold ubsan_halts.Z.DeflateState.D_CODES in Hi; lia|].
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { intros i Hi. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tzf_fc. cbv beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.BL_CODES)) with 19.
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_bl_tree_fc
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      ubsan_halts.Z.DeflateState.BL_CODES in *.
    symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.fill_tzf;
      [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { intros i Hi. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tzf_dl.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.tree_of. cbn
    [PngModel.Trees.tr_dl].
    symmetry. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.nn_in_eq;
      [unfold ubsan_halts.Z.DeflateState.BL_CODES in Hi; lia|].
    unfold S, dinitG. cbn [ubsan_halts.Z.DeflateState.ds_bl_tree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { intros i Hi. unfold ubsan_halts.Z.DeflateState.MAX_BITS in Hi.
    change (PngModel.Trees.ts_blcount (PngModel.Trees.tr_init
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.ts_of S))) i)
      with (if (0 <=? i) && (i <? 16) then arr_get (ubsan_halts.Z.DeflateState.ds_bl_count S) i else 0).
    replace ((0 <=? i) && (i <? 16)) with true by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
    reflexivity. }
  split; [intros i _; reflexivity|].
  split; [intros i _; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  reflexivity.
Qed.

(** The stream: the call on both sides; the check value is the wrap's start (gzip: crc32's, through
    [BrCrc.br_crc32_init]; zlib / raw: the same term on both sides). *)
Lemma g_strm_rel : forall G wrap w m lv sg inp ao, Forall (fun b => 0 <= b < 256) inp ->
  strm_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao) [] [].
Proof.
  intros G wrap w m lv sg inp ao Hb.
  unfold strm_rel. cbv zeta.
  unfold s5_entryg, s5_callg. autorewrite with s5f_strm.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.map_mod_bytes inp Hb).
  cbn [ubsan_halts.Z.DeflateState.cstrm_of_call ubsan_halts.Z.DeflateState.cs_input
    ubsan_halts.Z.DeflateState.cs_next_in ubsan_halts.Z.DeflateState.cs_avail_in zc_input zc_avail_out zc_strm].
  assert (Hz0 : 0 <= zlength inp) by apply zlength_nonneg.
  split; [lia|]. split; [exact Hz0|]. split; [rewrite arr_len_of_list; lia|].
  split.
  { intros i Hi. rewrite arr_len_of_list in Hi. rewrite MEntry.m_arr_get_of_list by exact Hi.
    apply (Forall_nth (fun b => 0 <= b < 256) inp); [exact Hb | unfold zlength in Hi; lia]. }
  split; [apply MEntry.m_slice_of_list|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [|reflexivity].
  (* the check value: gzip's crc32 start, or the same adler start on both sides *)
  destruct (Z.eqb_spec wrap 2) as [->|_]; [exact (eq_sym BrCrc.br_crc32_init)|reflexivity].
Qed.

Theorem dm_entry_g : forall G wrap w m lv sg inp ao, 0 <= m -> 0 <= lv <= 9 -> Forall (fun b => 0 <= b < 256) inp ->
  dst_rel (s5_entryg G wrap w m lv sg inp ao) (rt_entryg G wrap w m lv sg inp ao) [] [].
Proof.
  intros G wrap w m lv sg inp ao Hm Hl Hb. unfold dst_rel.
  split; [exact (g_geom_rel G wrap w m lv sg inp ao Hl)|].
  split; [exact (g_lz_rel G wrap w m lv sg inp ao)|].
  split; [exact (g_bw_rel G wrap w m lv sg inp ao Hm)|].
  split; [exact (g_sym_rel G wrap w m lv sg inp ao Hm)|].
  split; [exact (g_tree_rel G wrap w m lv sg inp ao)|].
  exact (g_strm_rel G wrap w m lv sg inp ao Hb).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  mt_inv_g at RT's entry                                                *)
(* ------------------------------------------------------------------------- *)

Lemma rt_g_scalars : forall G wrap w m lv sg inp ao,
  let l := RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao) in
  RtDeflate14.ls_strstart l = 0 /\ RtDeflate14.ls_lookahead l = 0 /\ RtDeflate14.ls_blockstart l = 0 /\
    RtDeflate14.ls_insert l = 0
  /\ RtDeflate14.ls_matchlen l = 2 /\ RtDeflate14.ls_prevlen l = 2 /\ RtDeflate14.ls_matchavail l = 0 /\
    RtDeflate14.ls_highwater l = 0
  /\ RtDeflate14.ls_windowsize l = 2 * Z.shiftl 1 w.
Proof. intros G wrap w m lv sg inp ao l. repeat split; reflexivity. Qed.

Theorem dm_entry_g_mt : forall G wrap w m lv sg inp ao,
  geom_ok w m -> 0 <= wrap <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 -> Chunk.zlen inp < 67108864 ->
  mt_inv_g w m (rt_entryg G wrap w m lv sg inp ao).
Proof.
  intros G wrap w m lv sg inp ao Hg Hwr Hl Hsg Hcap.
  pose proof Hg as (Hw & Hm).
  assert (Hlv : Chunk.dg_level (cf_geom_g wrap lv w m sg) = lv)
    by (unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_level]; apply MEntry.m_zdefl_level; lia).
  assert (Hz0 : 0 <= Chunk.zlen inp) by (unfold Chunk.zlen; lia).
  pose proof (shl1_w w Hw) as Ws.
  pose proof (shl1_pos (m + 7) ltac:(lia)) as Hs.
  destruct (rt_g_scalars G wrap w m lv sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
  assert (Ewr : RtDeflate14.d_wrap (rt_entryg G wrap w m lv sg inp ao) = wrap) by reflexivity.
  assert (Ein : RtDeflate14.zs_in (RtDeflate14.d_strm (rt_entryg G wrap w m lv sg inp ao)) = inp) by reflexivity.
  assert (Edn : RtDeflate14.zs_done (RtDeflate14.d_strm (rt_entryg G wrap w m lv sg inp ao)) = []) by reflexivity.
  assert (Eti : RtDeflate14.zs_totalin (RtDeflate14.d_strm (rt_entryg G wrap w m lv sg inp ao)) = 0) by reflexivity.
  constructor.
  all: try change (RtDeflate14.d_cfg (rt_entryg G wrap w m lv sg inp ao)) with (cf_geom_g wrap lv w m sg).
  - exact Hg.
  - rewrite Hlv. lia.
  - rewrite Ewr, Hlv. reflexivity.
  - rewrite Ewr. exact Hwr.
  - unfold rb_ok. rewrite Ewr, Eti, Ein. split; [lia|]. lia.
  - constructor.
    all: try change (RtDeflate14.d_cfg (rt_entryg G wrap w m lv sg inp ao)) with (cf_geom_g wrap lv w m sg).
    + unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. change (Chunk.dg_hash_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 (m + 7)) in Hi.
        rewrite (rt_g_head G wrap w m lv sg inp ao i Hi). unfold RtDeflate14.NIL. split; [lia | left; reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. change (Chunk.dg_hash_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 (m + 7)) in Hi.
        exact (rt_g_head G wrap w m lv sg inp ao i Hi).
    + change (Chunk.dg_w_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 w). lia.
    + reflexivity.
    + rewrite Sws. reflexivity.
    + rewrite Ss. lia.
    + rewrite Sla. lia.
    + rewrite Ss, Sla, Sws. lia.
    + rewrite Sins, Ss. lia.
    + reflexivity.
    + split; [change (Chunk.dg_hash_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 (m + 7)); lia | reflexivity].
    + exists w. split; [lia|]. change (Chunk.dg_w_size (cf_geom_g wrap lv w m sg)) with (Z.shiftl 1 w).
      apply Z.shiftl_1_l.
  - intros _. unfold MsDefs.ms_fast_inv. rewrite Sml, Spl. unfold Chunk.MIN_MATCH. lia.
  - intros _. unfold MsDefs.ms_slow_inv. rewrite Sml. unfold Chunk.MIN_MATCH.
    split; [left; lia | intros H; lia].
  - intros i Hi.
    change (RtDeflate14.ls_window (RtDeflate14.d_ls (rt_entryg G wrap w m lv sg inp ao)) i)
      with (arr_get (ubsan_halts.Z.DeflateState.ds_window (dinitG G wrap w m lv sg)) i).
    unfold dinitG. cbn [ubsan_halts.Z.DeflateState.ds_window
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes. rewrite arr_get_init.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u8_range.
  - left. exact Sma.
  - rewrite Sml, Spl. lia.
  - rewrite Sbs, Ss. lia.
  - rewrite Shw. pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)). lia.
  - exists 0. rewrite Edn, Ss, Sla, Sbs, Sml. change (Chunk.zlen (@nil Z)) with 0.
    unfold Chunk.MIN_MATCH. split; [lia|]. split; [lia|]. split; [lia|]. split; intros H; lia.
  - (* B4: the entry's block is empty (block_start = strstart = 0, no symbol); the call's input is inp *)
    split; [apply blk_ok_flushed; [reflexivity | rewrite Sws; pose proof (shl1_pos w ltac:(lia)); lia | rewrite Ss, Sbs, Sma; lia]|].
    rewrite Ein. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
  - rewrite Sml. unfold Chunk.MIN_MATCH. intros H; lia.
  - unfold cf_strat. change (Chunk.dg_strategy (cf_geom_g wrap lv w m sg)) with sg. unfold PngModel.Trees.Z_FIXED. lia.
Qed.
