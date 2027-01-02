(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MEntryGz — J2-G2 (g): gzio's deflate entry against RT's full junk entry (g-residue,           ).

    gzio's deflateInit2 (       's [DInit2c.dinitG2_of]) leaves S5 at [RefDeflSafeI5b.dFg] over the malloc junk
    [G] at wrap 2, windowBits 15, memLevel 8, the default strategy ([dinitG2] here, the same term).  zlib does not
    initialise the window, prev, match_start, prev_match, or the tree-state fields init_block leaves alone, so
    they hold that junk.

    RT's entry is [deflate_reset] with the SAME junk installed ([RtGzK.setD_junkk], the junk read off S5's state
    by [jk_of]).  With the call installed on both sides ([s5_gz_entry], [rt_gz_entry]), [dst_rel] holds for every
    junk and every level 0-9 ([dm_entry_gz]):
    - geometry: the same per-level configuration;
    - lz: the window and prev arrays and match_start / prev_match are RT's copies of S5's; head is cleared on
      both sides;
    - bits and symbols: both empty;
    - trees: RT's tree state is S5's junk with RT's own init_block applied, which is what S5's deflateReset did;
    - stream: the call.

    RT's half of the deflate call at this entry is [RtGzK.zr_deflate_k] ([rt_gz_call_eq]).  mt_inv at this entry is
    NOT proved here: the bridge's matcher invariants pin prev and match_start (note g2-junk-0130;               's
           option A weakens them).  DTopGz takes it as a premise. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.BuildChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro Core.SwTally Core.ZRTreeFacts
  Core.ZRTreeState Core.RtGzJ Core.RtGzK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.BrCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntry.
Import ListNotations.
(* [fb14]                     rt_gz_call_eq is ZRepro's RT one-shot by definition, so it stays on RT's own deflate
   (a NEW alias name, so importers keep RD); its consumers meet the 1.4 twin through the off-arm transfer *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The two entry states                                                  *)
(* ------------------------------------------------------------------------- *)

(** The stream before deflateInit2 (       's [DInstance.cs0]). *)
Definition cs0g : ubsan_halts.Z.DeflateState.cstrm := ubsan_halts.Z.DeflateState.mkCS (arr_make 0 0) 0 0 [] 0 0 0 0 0 0.

(** deflateInit2's state after deflateReset at wrap 2 over the junk [G] (       's [dinitG2_of G cs0 lv 0]). *)
Definition dinitG2 (G : N -> Z -> Z) (lv : Z) : ubsan_halts.Z.DeflateState.deflate_state :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg 0%N 1%N 2%N 3%N 4%N (G 0%N)
    (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs0g 2 15 8 lv 0 8.

(** gzio's deflate call (       's [call_strm]) installed. *)
Definition s5_gz_call (G : N -> Z -> Z) (lv : Z) (inp : list Z) (ao : Z) : ubsan_halts.Z.DeflateState.cstrm :=
  ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall (map (fun v => v mod 256) inp) ao
    (ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm (dinitG2 G lv)))).

Definition s5_gz_entry (G : N -> Z -> Z) (lv : Z) (inp : list Z) (ao : Z) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm (dinitG2 G lv) (s5_gz_call G lv inp ao).

(** minigzip S3 (g-residue,           ): the same entry at any strategy [sg].  minigzip opens with
    deflateInit2(lv, 8, 31, 8, sg), sg = data[0] % 4 (       's [dinitG2_of G cs0 lv sg]).  The strategy-0 names are
    G2's (DTopGz); sections 2-4 prove the entry at [sg], section 5 restates it at 0. *)
Definition dinitG2s (G : N -> Z -> Z) (lv sg : Z) : ubsan_halts.Z.DeflateState.deflate_state :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg 0%N 1%N 2%N 3%N 4%N (G 0%N)
    (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs0g 2 15 8 lv sg 8.

Definition s5_gz_calls (G : N -> Z -> Z) (lv sg : Z) (inp : list Z) (ao : Z) : ubsan_halts.Z.DeflateState.cstrm :=
  ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall (map (fun v => v mod 256) inp) ao
    (ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm (dinitG2s G lv sg)))).

Definition s5_gz_entrys (G : N -> Z -> Z) (lv sg : Z) (inp : list Z) (ao : Z) : ubsan_halts.Z.DeflateState.deflate_state
  :=
  ubsan_halts.Z.DeflateState.set_strm (dinitG2s G lv sg) (s5_gz_calls G lv sg inp ao).

(** RT's copy of the junk in an S5 state.  Each tree's [dl] is kept on its related range and only where it is
    nonnegative (S5's are u16), and bl_count only on [[0, 16)], so [ZRTreeInv] holds for any state. *)
Definition nn_in (n : Z) (a : arr) : Z -> Z :=
  fun i => if (0 <=? i) && (i <? n) && (0 <=? arr_get a i) then arr_get a i else 0.

Definition tree_of (n : Z) (fc dl : arr) : PngModel.Trees.Tree := PngModel.Trees.mkTree (fun i => arr_get fc i) (nn_in n
  dl).

Definition ts_of (s : ubsan_halts.Z.DeflateState.deflate_state) : PngModel.Trees.TSt :=
  PngModel.Trees.mkTSt
    (fun k => if k =? PngModel.Trees.TK_L then tree_of 573 (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s)
      (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s)
              else if k =? PngModel.Trees.TK_D then tree_of 61 (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s)
                (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s)
              else tree_of 39 (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s) (ubsan_halts.Z.DeflateState.ds_bl_tree_dl s))
    (fun k => if k =? PngModel.Trees.TK_L then ubsan_halts.Z.DeflateState.ds_l_max_code s else if k =?
      PngModel.Trees.TK_D then ubsan_halts.Z.DeflateState.ds_d_max_code s
              else ubsan_halts.Z.DeflateState.ds_bl_max_code s)
    (fun b => if (0 <=? b) && (b <? 16) then arr_get (ubsan_halts.Z.DeflateState.ds_bl_count s) b else 0)
    (fun i => arr_get (ubsan_halts.Z.DeflateState.ds_heap s) i) (ubsan_halts.Z.DeflateState.ds_heap_len s)
      (ubsan_halts.Z.DeflateState.ds_heap_max s) (fun i => arr_get (ubsan_halts.Z.DeflateState.ds_depth s) i)
    (PngModel.Trees.ts_symbuf PngModel.Trees.ts_new) (PngModel.Trees.ts_symnext PngModel.Trees.ts_new)
      (PngModel.Trees.ts_optlen PngModel.Trees.ts_new) (PngModel.Trees.ts_statlen PngModel.Trees.ts_new)
    (PngModel.Trees.ts_matches PngModel.Trees.ts_new) (PngModel.Trees.ts_bw PngModel.Trees.ts_new).

Lemma nn_in_nonneg : forall n a i, 0 <= nn_in n a i.
Proof.
  intros n a i. unfold nn_in.
  destruct ((0 <=? i) && (i <? n) && (0 <=? arr_get a i)) eqn:E; [|lia].
  rewrite !andb_true_iff, !Z.leb_le in E. lia.
Qed.

Lemma ts_of_ok : forall s, ZRTreeState.ZRTreeInv (PngModel.Trees.tr_init
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep (ts_of s))).
Proof.
  intros s. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.treeinv_keep.
  - intros b Hb. cbn [PngModel.Trees.ts_blcount ts_of].
    destruct ((0 <=? b) && (b <? 16)) eqn:E; [|reflexivity].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in E. lia.
  - intros i. unfold PngModel.Trees.t_len. cbn [PngModel.Trees.ts_trees ts_of PngModel.Trees.TK_L Z.eqb tree_of
    PngModel.Trees.tr_dl]. apply nn_in_nonneg.
  - intros i. unfold PngModel.Trees.t_len. cbn [PngModel.Trees.ts_trees ts_of PngModel.Trees.TK_L PngModel.Trees.TK_D
    Z.eqb Pos.eqb tree_of PngModel.Trees.tr_dl].
    apply nn_in_nonneg.
  - intros i. unfold PngModel.Trees.t_len. cbn [PngModel.Trees.ts_trees ts_of PngModel.Trees.TK_L PngModel.Trees.TK_D
    PngModel.Trees.TK_BL Z.eqb Pos.eqb tree_of PngModel.Trees.tr_dl].
    apply nn_in_nonneg.
Qed.

Definition jk_of (s : ubsan_halts.Z.DeflateState.deflate_state) :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.Junk :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.mkJunk (fun i => arr_get
    (ubsan_halts.Z.DeflateState.ds_window s) i) (fun i => arr_get (ubsan_halts.Z.DeflateState.ds_prev s) i)
             (ubsan_halts.Z.DeflateState.ds_prev_match s) (ubsan_halts.Z.DeflateState.ds_match_start s) (ts_of s)
               (ts_of_ok s).

(** RT's entry: deflate_reset with S5's junk, then the call. *)
Definition rt_gz_t0 (G : N -> Z -> Z) (lv : Z) : RtDeflate14.DSt :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.setD_junkk (jk_of (dinitG2 G lv))
    (RtDeflate14.deflate_reset (cf_geom_s 2 lv 0) 2).

Definition rt_gz_entry (G : N -> Z -> Z) (lv : Z) (inp : list Z) (ao : Z) : RtDeflate14.DSt :=
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout ao (RtDeflate14.setZ_in inp (RtDeflate14.d_strm (rt_gz_t0 G lv))))
    (rt_gz_t0 G lv).

(** RT's entry at strategy [sg]. *)
Definition rt_gz_t0s (G : N -> Z -> Z) (lv sg : Z) : RtDeflate14.DSt :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.setD_junkk (jk_of (dinitG2s G lv sg))
    (RtDeflate14.deflate_reset (cf_geom_s 2 lv sg) 2).

Definition rt_gz_entrys (G : N -> Z -> Z) (lv sg : Z) (inp : list Z) (ao : Z) : RtDeflate14.DSt :=
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout ao (RtDeflate14.setZ_in inp (RtDeflate14.d_strm (rt_gz_t0s G lv
    sg)))) (rt_gz_t0s G lv sg).

Lemma m_rt_new_gz : forall lv, 0 <= lv <= 9 ->
  RtDeflate14.defl_new lv 8 31 8 0 = Some (RtDeflate14.deflate_reset (cf_geom_s 2 lv 0) 2).
Proof.
  intros lv Hl. unfold RtDeflate14.defl_new, Chunk.defl_init2.
  rewrite MEntry.m_zdefl_level by lia.
  change (Chunk.defl_wrap 31) with (Some (2, 15)). cbv beta iota.
  assert (Hok : Chunk.defl_args_ok lv 8 15 8 0 2 = true).
  { unfold Chunk.defl_args_ok.
    rewrite (proj2 (Z.leb_le 0 lv)) by lia. rewrite (proj2 (Z.leb_le lv 9)) by lia.
    reflexivity. }
  rewrite Hok. reflexivity.
Qed.

(** RT's clean deflateInit2 at strategy [sg]: deflate_reset at the same geometry (the junk-free state
    [rt_gz_t0s] copies the junk into). *)
Lemma m_rt_new_gzs : forall lv sg, 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  RtDeflate14.defl_new lv 8 31 8 sg = Some (RtDeflate14.deflate_reset (cf_geom_s 2 lv sg) 2).
Proof.
  intros lv sg Hl Hs. unfold RtDeflate14.defl_new, Chunk.defl_init2.
  rewrite MEntry.m_zdefl_level by lia.
  change (Chunk.defl_wrap 31) with (Some (2, 15)). cbv beta iota.
  assert (Hok : Chunk.defl_args_ok lv 8 15 8 sg 2 = true).
  { unfold Chunk.defl_args_ok.
    rewrite (proj2 (Z.leb_le 0 lv)) by lia. rewrite (proj2 (Z.leb_le lv 9)) by lia.
    rewrite (proj2 (Z.leb_le 0 sg)) by lia. rewrite (proj2 (Z.leb_le sg 4)) by lia.
    reflexivity. }
  rewrite Hok. reflexivity.
Qed.

(** RT's one call at this entry is [zr_deflate_k]'s. *)
Lemma rt_gz_call_eq : forall G lv inp ao, 0 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.zr_deflate_k lv 31 ao (jk_of (dinitG2 G lv)) inp
  = match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.deflate 4 (rt_gz_entry G
    lv inp ao) with   (* [fb14] RT's own *)
    | RtDeflate14.DfUnmodelled => None
    | RtDeflate14.DfRet code t2 =>
        if Z.eqb code Base.Z_STREAM_END && OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.nilb
          (RtDeflate14.zs_in (RtDeflate14.d_strm t2))
        then Some (RtDeflate14.zs_out (RtDeflate14.d_strm t2)) else None
    end.
Proof.
  intros G lv inp ao Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.zr_deflate_k.
  change ZRepro.ZR_STRATEGY with 0.
  rewrite (m_rt_new_gz lv Hl). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  dst_rel at the entry, cluster by cluster                              *)
(* ------------------------------------------------------------------------- *)

Lemma gz_levels : forall lv, 0 <= lv <= 9 ->
  lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9.
Proof. intros lv H. lia. Qed.

(** The per-level configuration: S5's table and RT's agree. *)
Lemma gz_cfg_eq : forall G lv sg, 0 <= lv <= 9 ->
  ubsan_halts.Z.DeflateState.ds_good_match (dinitG2s G lv sg) = Chunk.dg_good_match (cf_geom_s 2 lv sg)
  /\ ubsan_halts.Z.DeflateState.ds_max_lazy_match (dinitG2s G lv sg) = Chunk.dg_max_lazy_match (cf_geom_s 2 lv sg)
  /\ ubsan_halts.Z.DeflateState.ds_nice_match (dinitG2s G lv sg) = Chunk.dg_nice_match (cf_geom_s 2 lv sg)
  /\ ubsan_halts.Z.DeflateState.ds_max_chain_length (dinitG2s G lv sg) = Chunk.dg_max_chain_length (cf_geom_s 2 lv sg).
Proof.
  intros G lv sg Hl.
  destruct (gz_levels lv Hl) as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ] ] ] ] ];
    (split; [|split; [|split]]); reflexivity.
Qed.

Lemma gz_geom_rel : forall G lv sg inp ao, 0 <= lv <= 9 ->
  geom_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao Hl.
  destruct (gz_cfg_eq G lv sg Hl) as (C1 & C2 & C3 & C4).
  unfold geom_rel. cbv zeta.
  change (RtDeflate14.d_cfg (rt_gz_entrys G lv sg inp ao)) with (cf_geom_s 2 lv sg).
  unfold s5_gz_entrys. autorewrite with s5f_strm.
  split; [cbn [ubsan_halts.Z.DeflateState.ds_level dinitG2s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; unfold cf_geom_s,
    Chunk.defl_geom_wrap; cbn [Chunk.dg_level];
          symmetry; apply MEntry.m_zdefl_level; lia|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  reflexivity.
Qed.

Lemma gz_head_len : forall G lv sg, arr_len (ubsan_halts.Z.DeflateState.ds_head (dinitG2s G lv sg)) = 32768.
Proof.
  intros G lv sg. cbn [ubsan_halts.Z.DeflateState.ds_head dinitG2s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg].
  rewrite arr_len_fill, arr_len_set. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_ush. rewrite arr_len_init.
    reflexivity.
Qed.

Lemma gz_head0 : forall G lv sg i, 0 <= i < 32768 -> arr_get (ubsan_halts.Z.DeflateState.ds_head (dinitG2s G lv sg)) i =
  0.
Proof.
  intros G lv sg i Hi. unfold dinitG2s. apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg_head0. change (Z.shiftl 1
    (8 + 7)) with 32768. exact Hi.
Qed.

Lemma rt_gz_head : forall G lv sg inp ao i, 0 <= i < 32768 ->
  RtDeflate14.ls_head (RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao)) i = 0.
Proof.
  intros G lv sg inp ao i Hi.
  change (RtDeflate14.ls_head (RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao)) i)
    with (if (0 <=? i) && (i <? Chunk.dg_hash_size (cf_geom_s 2 lv sg)) then RtDeflate14.NIL else Base.zzero i).
  change (Chunk.dg_hash_size (cf_geom_s 2 lv sg)) with 32768.
  replace ((0 <=? i) && (i <? 32768)) with true
    by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma gz_lz_rel : forall G lv sg inp ao,
  lz_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao.
  unfold lz_rel. cbv zeta.
  unfold s5_gz_entrys. autorewrite with s5f_strm.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u32_range (G
    0%N) 164 0) as Rpm.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u32_range (G
    0%N) 176 0) as Rms.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [rewrite gz_head_len; reflexivity|].
  split; [intros i _; reflexivity|].
  split; [intros i _; reflexivity|].
  split.
  { intros i Hi. change (ubsan_halts.Z.DeflateState.ds_hash_size (dinitG2s G lv sg)) with 32768 in Hi.
    rewrite (gz_head0 G lv sg i Hi), (rt_gz_head G lv sg inp ao i Hi). reflexivity. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { change (ubsan_halts.Z.DeflateState.ds_prev_match (dinitG2s G lv sg)) with (init_u32 (G 0%N) 164 0).
    change (RtDeflate14.ls_prevmatch (RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao))) with (init_u32 (G 0%N) 164 0).
    symmetry. apply wrap32_id. exact Rpm. }
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { change (ubsan_halts.Z.DeflateState.ds_match_start (dinitG2s G lv sg)) with (init_u32 (G 0%N) 176 0).
    change (RtDeflate14.ls_matchstart (RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao))) with (init_u32 (G 0%N) 176 0).
    symmetry. apply wrap32_id. exact Rms. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; reflexivity.
Qed.

Lemma gz_bw_rel : forall G lv sg inp ao,
  bw_rel (s5_gz_entrys G lv sg inp ao) (PngModel.Trees.ts_bw (RtDeflate14.d_ts (rt_gz_entrys G lv sg inp ao))).
Proof.
  intros G lv sg inp ao. unfold bw_rel, pend_rel.
  unfold s5_gz_entrys. autorewrite with s5f_strm.
  split; [|split; reflexivity].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending_out dinitG2s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; lia|].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending dinitG2s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]; lia|].
  split; [cbn [ubsan_halts.Z.DeflateState.ds_pending_out ubsan_halts.Z.DeflateState.ds_pending
    ubsan_halts.Z.DeflateState.ds_pending_buf dinitG2s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg];
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes; rewrite
            arr_len_init; change (Z.shiftl 1 (8 + 6)) with 16384; lia|].
  reflexivity.
Qed.

Lemma gz_sym_rel : forall G lv sg inp ao,
  sym_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao. unfold sym_rel. cbv zeta.
  unfold s5_gz_entrys. autorewrite with s5f_strm.
  cbn [ubsan_halts.Z.DeflateState.ds_sym_next ubsan_halts.Z.DeflateState.ds_sym_end
    ubsan_halts.Z.DeflateState.ds_lit_bufsize ubsan_halts.Z.DeflateState.ds_pending_buf
    ubsan_halts.Z.DeflateState.ds_pending_out ubsan_halts.Z.DeflateState.ds_pending
       dinitG2s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes. rewrite arr_len_init.
  split; [reflexivity|].
  split; [change (Z.shiftl 1 (8 + 6)) with 16384; lia|].
  split; [intros i Hi; lia|].
  split; [change (Z.shiftl 1 (8 + 6)) with 16384; lia|].
  intros H. lia.
Qed.

(** RT's init_block clears the low frequencies and keeps the rest. *)
Lemma tzf_fc : forall n fc dl i,
  PngModel.Trees.tr_fc (PngModel.Trees.tree_zero_freq n 0 (PngModel.Trees.mkTree fc dl)) i = if (0 <=? i) && (i <?
    Z.of_nat n) then 0 else fc i.
Proof.
  intros n fc dl i.
  change (PngModel.Trees.tr_fc (PngModel.Trees.tree_zero_freq n 0 (PngModel.Trees.mkTree fc dl)) i)
    with (PngModel.Trees.t_freq (PngModel.Trees.tree_zero_freq n 0 (PngModel.Trees.mkTree fc dl)) i).
  rewrite SwTally.tree_zero_freq_spec. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma tzf_dl : forall n i0 t i, PngModel.Trees.tr_dl (PngModel.Trees.tree_zero_freq n i0 t) i = PngModel.Trees.tr_dl t
  i.
Proof.
  intros n i0 t i.
  change (PngModel.Trees.tr_dl (PngModel.Trees.tree_zero_freq n i0 t) i) with (PngModel.Trees.t_len
    (PngModel.Trees.tree_zero_freq n i0 t) i).
  rewrite ZRTreeFacts.tree_zero_freq_len. reflexivity.
Qed.

Lemma nn_in_eq : forall n (a : arr) i, 0 <= i < n -> 0 <= arr_get a i -> nn_in n a i = arr_get a i.
Proof.
  intros n a i Hi Ha. unfold nn_in.
  replace ((0 <=? i) && (i <? n) && (0 <=? arr_get a i)) with true
    by (symmetry; rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
  reflexivity.
Qed.

(** An array S5 cleared on [[0, n)], read through RT's init_block clearing of the same range. *)
Lemma fill_tzf : forall (Y : arr) n i, 0 <= i < arr_len Y -> 0 <= n ->
  (if (0 <=? i) && (i <? n) then 0 else arr_get (arr_fill Y 0 n 0) i) = arr_get (arr_fill Y 0 n 0) i.
Proof.
  intros Y n i Hi Hn.
  destruct ((0 <=? i) && (i <? n)) eqn:E; [|reflexivity].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in E.
  rewrite arr_get_fill. unfold arr_inb.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && ((0 <=? i) && (i <? arr_len Y))) with true
    by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
  reflexivity.
Qed.

Local Ltac tsx :=
  cbn [RtDeflate14.d_ts RtDeflate14.setD_strm RtDeflate14.setD_ts RtDeflate14.setD_ls rt_gz_entrys rt_gz_t0s
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.setD_junkk jk_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.jk_ts].

Lemma gz_tree_rel : forall G lv sg inp ao,
  tree_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao. unfold tree_rel. cbv zeta.
  unfold s5_gz_entrys. autorewrite with s5f_strm. tsx.
  set (S := dinitG2s G lv sg).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep (ts_of S))) PngModel.Trees.TK_L)
    with (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0
            (tree_of 573 (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl S)))
              PngModel.Trees.END_BLOCK 1).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep (ts_of S))) PngModel.Trees.TK_D)
    with (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0 (tree_of 61
      (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl S))).
  change (PngModel.Trees.ts_trees (PngModel.Trees.tr_init
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep (ts_of S))) PngModel.Trees.TK_BL)
    with (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0 (tree_of 39
      (ubsan_halts.Z.DeflateState.ds_bl_tree_fc S) (ubsan_halts.Z.DeflateState.ds_bl_tree_dl S))).
  split.
  { (* L freqs: S5 cleared [0, 286) and set END_BLOCK to 1, as RT's init_block does *)
    intros i Hi. unfold ubsan_halts.Z.DeflateState.HEAP_SIZE in Hi.
    unfold PngModel.Trees.t_setfreq. cbn [PngModel.Trees.tr_fc]. unfold Base.zset. unfold tree_of. rewrite tzf_fc. cbv
      beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.L_CODES)) with 286. unfold PngModel.Trees.END_BLOCK.
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc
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
      symmetry. apply fill_tzf; [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { (* L lengths.  Through the t_len lemmas: a conversion between [tr_dl (t_setfreq T ..)] and [tr_dl T] makes
       the kernel compare the two 286-deep frequency closures (measured: a Qed past 120 s). *)
    intros i Hi.
    change (PngModel.Trees.tr_dl (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat
      PngModel.Trees.L_CODES) 0
              (tree_of 573 (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl
                S))) PngModel.Trees.END_BLOCK 1) i)
      with (PngModel.Trees.t_len (PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat
        PngModel.Trees.L_CODES) 0
              (tree_of 573 (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc S) (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl
                S))) PngModel.Trees.END_BLOCK 1) i).
    rewrite BuildChain.dl_setfreq, ZRTreeFacts.tree_zero_freq_len.
    unfold PngModel.Trees.t_len, tree_of. cbn [PngModel.Trees.tr_dl].
    symmetry. apply nn_in_eq; [unfold ubsan_halts.Z.DeflateState.HEAP_SIZE in Hi; lia|].
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { (* D freqs *)
    intros i Hi. unfold tree_of. rewrite tzf_fc. cbv beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.D_CODES)) with 30.
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      ubsan_halts.Z.DeflateState.D_CODES in *.
    symmetry. apply fill_tzf; [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { (* D lengths *)
    intros i Hi. rewrite tzf_dl. unfold tree_of. cbn [PngModel.Trees.tr_dl].
    symmetry. apply nn_in_eq; [unfold ubsan_halts.Z.DeflateState.D_CODES in Hi; lia|].
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { (* BL freqs *)
    intros i Hi. unfold tree_of. rewrite tzf_fc. cbv beta.
    change (Z.of_nat (Z.to_nat PngModel.Trees.BL_CODES)) with 19.
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_bl_tree_fc
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      ubsan_halts.Z.DeflateState.BL_CODES in *.
    symmetry. apply fill_tzf; [unfold ubsan_halts.Z.DeflateState.arr_u16_of; rewrite arr_len_init; lia | lia]. }
  split.
  { (* BL lengths *)
    intros i Hi. rewrite tzf_dl. unfold tree_of. cbn [PngModel.Trees.tr_dl].
    symmetry. apply nn_in_eq; [unfold ubsan_halts.Z.DeflateState.BL_CODES in Hi; lia|].
    unfold S, dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_bl_tree_dl
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.u16_cells. }
  split.
  { (* bl_count *)
    intros i Hi. unfold ubsan_halts.Z.DeflateState.MAX_BITS in Hi.
    change (PngModel.Trees.ts_blcount (PngModel.Trees.tr_init
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.RtGzK.ts_keep (ts_of S))) i)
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

Lemma map_mod_bytes : forall l, Forall (fun b => 0 <= b < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  intros l H. induction H as [|b l Hb Hl IH]; [reflexivity|].
  cbn [map]. rewrite IH, Z.mod_small by lia. reflexivity.
Qed.

Lemma gz_strm_rel : forall G lv sg inp ao, Forall (fun b => 0 <= b < 256) inp ->
  strm_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao) [] [].
Proof.
  intros G lv sg inp ao Hb.
  unfold strm_rel. cbv zeta.
  unfold s5_gz_entrys, s5_gz_calls. autorewrite with s5f_strm.
  rewrite (map_mod_bytes inp Hb).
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
  split; [exact (eq_sym BrCrc.br_crc32_init)|].
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The entry                                                             *)
(* ------------------------------------------------------------------------- *)

Theorem dm_entry_gz_s : forall G lv sg inp ao, 0 <= lv <= 9 -> Forall (fun b => 0 <= b < 256) inp ->
  dst_rel (s5_gz_entrys G lv sg inp ao) (rt_gz_entrys G lv sg inp ao) [] [].
Proof.
  intros G lv sg inp ao Hl Hb. unfold dst_rel.
  split; [exact (gz_geom_rel G lv sg inp ao Hl)|].
  split; [exact (gz_lz_rel G lv sg inp ao)|].
  split; [exact (gz_bw_rel G lv sg inp ao)|].
  split; [exact (gz_sym_rel G lv sg inp ao)|].
  split; [exact (gz_tree_rel G lv sg inp ao)|].
  exact (gz_strm_rel G lv sg inp ao Hb).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  mt_inv at the entry (J2-G2 batch,                       option A)      *)
(* ------------------------------------------------------------------------- *)

(** RT's entry scalars: deflateReset's. *)
Lemma rt_gz_scalars : forall G lv sg inp ao,
  let l := RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao) in
  RtDeflate14.ls_strstart l = 0 /\ RtDeflate14.ls_lookahead l = 0 /\ RtDeflate14.ls_blockstart l = 0 /\
    RtDeflate14.ls_insert l = 0
  /\ RtDeflate14.ls_matchlen l = 2 /\ RtDeflate14.ls_prevlen l = 2 /\ RtDeflate14.ls_matchavail l = 0 /\
    RtDeflate14.ls_highwater l = 0
  /\ RtDeflate14.ls_windowsize l = 65536.
Proof. intros G lv sg inp ao l. repeat split; reflexivity. Qed.

(** With the matcher invariants weakened to what zlib guarantees (the reachable [prev] slots, match_start only
    while a match is pending), gzio's malloc junk no longer stands in the way: [mt_inv] holds at RT's entry for
    every junk. *)
Theorem dm_entry_gz_mt_s : forall G lv sg inp ao, 0 <= lv <= 9 -> 0 <= sg <= 4 -> Chunk.zlen inp < 67108864 ->
  mt_inv (rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao Hl Hsg Hcap.
  assert (Hlv : Chunk.dg_level (cf_geom_s 2 lv sg) = lv)
    by (unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_level]; apply MEntry.m_zdefl_level; lia).
  assert (Hz0 : 0 <= Chunk.zlen inp) by (unfold Chunk.zlen; lia).
  destruct (rt_gz_scalars G lv sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
  assert (Ewr : RtDeflate14.d_wrap (rt_gz_entrys G lv sg inp ao) = 2) by reflexivity.
  assert (Ein : RtDeflate14.zs_in (RtDeflate14.d_strm (rt_gz_entrys G lv sg inp ao)) = inp) by reflexivity.
  assert (Edn : RtDeflate14.zs_done (RtDeflate14.d_strm (rt_gz_entrys G lv sg inp ao)) = []) by reflexivity.
  assert (Eti : RtDeflate14.zs_totalin (RtDeflate14.d_strm (rt_gz_entrys G lv sg inp ao)) = 0) by reflexivity.
  constructor.
  all: try change (RtDeflate14.d_cfg (rt_gz_entrys G lv sg inp ao)) with (cf_geom_s 2 lv sg).
  - rewrite Hlv. lia.
  - rewrite Ewr, Hlv. reflexivity.
  - right. exact Ewr.
  - unfold rb_ok. rewrite Ewr, Eti, Ein. split; [right; right; reflexivity|]. lia.
  - constructor.
    all: try change (RtDeflate14.d_cfg (rt_gz_entrys G lv sg inp ao)) with (cf_geom_s 2 lv sg).
    + unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. rewrite (rt_gz_head G lv sg inp ao i Hi). unfold RtDeflate14.NIL. split; [lia | left; reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. exact (rt_gz_head G lv sg inp ao i Hi).
    + change (Chunk.dg_w_size (cf_geom_s 2 lv sg)) with 32768. lia.
    + reflexivity.
    + rewrite Sws. reflexivity.
    + rewrite Ss. lia.
    + rewrite Sla. lia.
    + rewrite Ss, Sla, Sws. lia.
    + rewrite Sins, Ss. lia.
    + reflexivity.
    + split; [change (Chunk.dg_hash_size (cf_geom_s 2 lv sg)) with 32768; lia | reflexivity].
    + exists 15. split; [lia | reflexivity].
  - intros _. unfold MsDefs.ms_fast_inv. rewrite Sml, Spl. unfold Chunk.MIN_MATCH. lia.
  - intros _. unfold MsDefs.ms_slow_inv. rewrite Sml. unfold Chunk.MIN_MATCH.
    split; [left; lia | intros H; lia].
  - intros i Hi.
    change (RtDeflate14.ls_window (RtDeflate14.d_ls (rt_gz_entrys G lv sg inp ao)) i) with (arr_get
      (ubsan_halts.Z.DeflateState.ds_window (dinitG2s G lv sg)) i).
    unfold dinitG2s. cbn [ubsan_halts.Z.DeflateState.ds_window
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg]. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes. rewrite arr_get_init.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.init_u8_range.
  - left. exact Sma.
  - rewrite Sml, Spl. lia.
  - rewrite Sbs, Ss. lia.
  - rewrite Shw. lia.
  - exists 0. rewrite Edn, Ss, Sla, Sbs, Sml. change (Chunk.zlen (@nil Z)) with 0.
    unfold Chunk.MIN_MATCH. split; [lia|]. split; [lia|]. split; [lia|]. split; intros H; lia.
  - (* B4: the entry's block is empty (block_start = strstart = 0, no symbol); the call's input is inp *)
    split; [apply blk_ok_flushed; [reflexivity | rewrite Sws; lia | rewrite Ss, Sbs, Sma; lia]|].
    rewrite Ein. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
  - rewrite Sml. unfold Chunk.MIN_MATCH. intros H; lia.
  - unfold cf_strat. change (Chunk.dg_strategy (cf_geom_s 2 lv sg)) with sg. unfold PngModel.Trees.Z_FIXED. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  G2's strategy-0 statements (DTopGz)                                   *)
(* ------------------------------------------------------------------------- *)

Theorem dm_entry_gz : forall G lv inp ao, 0 <= lv <= 9 -> Forall (fun b => 0 <= b < 256) inp ->
  dst_rel (s5_gz_entry G lv inp ao) (rt_gz_entry G lv inp ao) [] [].
Proof. intros G lv inp ao Hl Hb. exact (dm_entry_gz_s G lv 0 inp ao Hl Hb). Qed.

Theorem dm_entry_gz_mt : forall G lv inp ao, 0 <= lv <= 9 -> Chunk.zlen inp < 67108864 ->
  mt_inv (rt_gz_entry G lv inp ao).
Proof. intros G lv inp ao Hl Hcap. exact (dm_entry_gz_mt_s G lv 0 inp ao Hl ltac:(lia) Hcap). Qed.
