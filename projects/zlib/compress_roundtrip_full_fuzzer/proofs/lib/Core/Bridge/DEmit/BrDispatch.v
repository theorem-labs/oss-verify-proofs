(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrDispatch — pair D12 of           the compression-function dispatch, S5 vs RT,
    at compress_fuzzer's [Z_FINISH].

    S5's [run_compress_func] and RT's [dispatch] pick the same block function: level 0 is
    [deflate_stored]; at levels 1-9 Z_HUFFMAN_ONLY is [deflate_huff] and Z_RLE [deflate_rle]
    (pair D16, J2: group M's [dm_deflate_huff] / [dm_deflate_rle]); otherwise (the default,
    Z_FILTERED, Z_FIXED) levels 1-3 are [deflate_fast] and 4-9 [deflate_slow] (RT reads
    [cfg_func level]).  The block pairs are group M's [dm_deflate_fast] / [dm_deflate_slow] /
    [dm_deflate_huff] / [dm_deflate_rle] and port-small's [DStoredIface.br_deflate_stored]
    (D13), whose S5 precondition [blk_pre] this file names per level. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** J2: the strategy is one zlib accepts (0 .. Z_FIXED); kept under its J2-S1 name. *)
Lemma mt_strategy_s1 : forall t, mt_inv t -> cf_strat (Chunk.dg_strategy (RtDeflate14.d_cfg t)).
Proof. intros t H. exact (mt_strat _ H). Qed.

(** The S5 invariant the block function of a level needs: D13's at level 0 (with the window
    still empty, [strstart = block_start = 0], and no symbols), group D's emission invariant
    otherwise. *)
Definition blk_pre (level : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  if Z.eqb level 0 then DStoredIface.st_inv s /\ ubsan_halts.Z.DeflateState.ds_lookahead s = 0 /\
    ubsan_halts.Z.DeflateState.ds_sym_next s = 0
                        /\ ubsan_halts.Z.DeflateState.ds_strstart s = 0 /\ ubsan_halts.Z.DeflateState.ds_block_start s =
                          0
  else em_inv s.

(** What the trailer pair of a level needs afterwards: D13 keeps the symbol buffer empty
    (for [DZHeader.pair_deflate_trailer]); M's pairs keep [mt_inv], whose [wrap = 1] the
    live-symbols trailer ([DZTrailLive]) asks for. *)
Definition blk_post (level : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  if Z.eqb level 0 then ubsan_halts.Z.DeflateState.ds_sym_next s = 0 else mt_inv t.

Theorem br_dispatch : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> blk_pre (Chunk.dg_level (RtDeflate14.d_cfg t)) s ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s 4)) = fst (RtDeflate14.dispatch 4 t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s 4)) (snd (RtDeflate14.dispatch 4 t)) pre_out pre_in
  /\ blk_post (Chunk.dg_level (RtDeflate14.d_cfg t)) (fst (ubsan_halts.Z.Deflate.run_compress_func s 4)) (snd
    (RtDeflate14.dispatch 4 t)).
Proof.
  intros s t pre_out pre_in Hrel Hmt.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof (mt_level _ Hmt) as HL. pose proof (mt_strategy_s1 _ Hmt) as Hs1.
  unfold blk_pre, blk_post. unfold ubsan_halts.Z.Deflate.run_compress_func, RtDeflate14.dispatch, Chunk.cfg_func.
  rewrite Hlev, Hstr.
  (* J2: one case per strategy.  The default, Z_FILTERED and Z_FIXED take the level's own block function (the huff /
     rle tests compute to false); Z_HUFFMAN_ONLY and Z_RLE take D16's pairs at every level 1-9. *)
  unfold cf_strat, PngModel.Trees.Z_FIXED in Hs1.
  assert (Hs5 : Chunk.dg_strategy (RtDeflate14.d_cfg t) = 0 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 1
                \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 4 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 2
                \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 3) by lia.
  destruct Hs5 as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0;
  (destruct (Z.eqb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) as [E0|E0]; intros Hinv;
   [ destruct Hinv as (Hst & Hla & Hsn & Hss & Hbs);
     destruct (DStoredIface.br_deflate_stored s t pre_out pre_in Hrel Hmt Hst E0 Hla Hsn Hss Hbs) as (A & B & C & _);
     split; [exact A|]; split; [exact B | exact C]
   | ]).
  1-3: destruct (Z.leb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [L3|L3];
     [ destruct (dm_deflate_fast s t pre_out pre_in 4 Hrel Hmt Hinv ltac:(lia)) as (A & B & C & _);
       split; [exact A|]; split; [exact B | exact C]
     | destruct (dm_deflate_slow s t pre_out pre_in 4 Hrel Hmt Hinv ltac:(lia)) as (A & B & C & _);
       split; [exact A|]; split; [exact B | exact C] ].
  - destruct (dm_deflate_huff s t pre_out pre_in 4 Hrel Hmt Hinv) as (A & B & C & _).
    split; [exact A|]; split; [exact B | exact C].
  - destruct (dm_deflate_rle s t pre_out pre_in 4 Hrel Hmt Hinv) as (A & B & C & _).
    split; [exact A|]; split; [exact B | exact C].
Qed.

