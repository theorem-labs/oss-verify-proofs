(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Import -(notations) DslState.
Import ListNotations.



Local Lemma buffer m old blk arena table key data :
  obuf_cellsA m (blk :: arena) table key data ->
  obuf_cellsA old arena table key data -> obuf_cellsA m arena table key data.
Proof.
  destruct data as [data|]; [|trivial].
  intros (p & entry & _ & cells) (q & same & location & _).
  rewrite entry in same. injection same as <-.
  exists p. exact (conj entry (conj location cells)).
Qed.

Local Lemma header m old blk arena table row :
  head_repA m (blk :: arena) table row -> head_repA old arena table row ->
  head_repA m arena table row.
Proof.
  destruct row as [id g].
  intros (positive & (p & entry & _ & cells) & extra & name & comment)
         (_ & (q & same & location & _) & extra0 & name0 & comment0).
  rewrite entry in same. injection same as <-.
  split; [exact positive|]. split.
  - exists p. exact (conj entry (conj location cells)).
  - split; [eapply buffer; eassumption|]. split; eapply buffer; eassumption.
Qed.

Local Lemma view m old blk arena table t t0 row :
  DslZlibS.zt_heads t = DslZlibS.zt_heads t0 ->
  view_repA m (blk :: arena) table t row -> view_repA old arena table t0 row ->
  view_repA m arena table t row.
Proof.
  destruct row as [id g]. unfold view_repA.
  intros heads (extra & name & comment) original. rewrite <- heads in original.
  destruct original as (extra0 & name0 & comment0).
  split; [eapply buffer; eassumption|]. split; eapply buffer; eassumption.
Qed.

Local Lemma scratch_after_grant blk arena : (4 <= length arena)%nat ->
  sc_win_blkA (blk :: arena) = sc_win_blkA arena.
Proof.
  intros four. unfold sc_win_blkA. cbn [length].
  replace (S (length arena) - 4)%nat with (S (length arena - 4)) by lia. reflexivity.
Qed.

Local Lemma table_after_eviction m old blk arena table t t0 :
  trepA m t (blk :: arena) table -> trepA old t0 arena table ->
  DslZlibS.zt_heads t = DslZlibS.zt_heads t0 ->
  DslZlibS.zt_ibufs t = DslZlibS.zt_ibufs t0 -> trepA m t arena table.
Proof.
  intros (ih & (_ & win & found & size & bytes) & headers & unique & keys & apart & views & rows & ids)
         (_ & (four & _) & headers0 & _ & _ & _ & _ & rows0 & _) heads buffers.
  pose proof (scratch_after_grant blk arena four) as scratch.
  rewrite scratch in found. unfold trep_rangesA in apart. rewrite scratch in apart.
  rewrite <- heads in headers0. rewrite <- buffers in rows0.
  split; [exact ih|]. split; [split; [exact four|now exists win]|].
  split.
  - rewrite Forall_forall in *. intros row member. eapply header; eauto.
  - split; [exact unique|]. split; [exact keys|]. split; [exact apart|].
    split; [exact views|]. split; [|exact ids].
    rewrite Forall_forall in *. intros row member. eapply view; eauto.
Qed.



Theorem library_after_eviction {rc : runConstT} table blk arena i
    m d ps blocks old d0 ps0 blocks0 :
  librepFullAH table m d ps (blk :: arena) blocks ->
  librepFullAH table old d0 ps0 arena blocks0 ->
  DslZlibS.zt_heads (d_t d) = DslZlibS.zt_heads (d_t d0) ->
  DslZlibS.zt_ibufs (d_t d) = DslZlibS.zt_ibufs (d_t d0) ->
  d_h d = set_nth i (d_h d0) h_empty ->
  (forall j, j <> i -> nth j ps 0%Z = nth j ps0 0%Z) ->
  librepFullAH table m (sd_arena d (d_arena d0)) ps arena blocks.
Proof.
  intros (statics & (rep & slots) & mapped & ids & streams & _ & count & words & distinct & inv & data)
         (_ & (rep0 & slots0) & _ & _ & _ & four & _)
         heads buffers cleared unchanged.
  assert (empty : h_p (nth i (d_h d) h_empty) = None).
  { rewrite cleared. destruct (Nat.lt_ge_cases i (length (d_h d0))) as [inside|outside].
    - rewrite nth_set_nth_same by exact inside. reflexivity.
    - rewrite nth_overflow by (rewrite length_set_nth; exact outside). reflexivity. }
  assert (ranges : tfpA (d_t d) (blk :: arena) table = tfpA (d_t d) arena table).
  { unfold tfpA, trep_rangesA. rewrite (scratch_after_grant blk arena four). reflexivity. }
  rewrite ranges in streams, data.
  split; [exact statics|]. split.
  - split; [exact (table_after_eviction m old blk arena table _ _ rep rep0 heads buffers)|].
    intros j bound. destruct (slots j bound) as (kind & ptr & payload).
    split; [exact kind|]. split; [exact ptr|].
    change (nth j (d_h (sd_arena d (d_arena d0))) h_empty) with (nth j (d_h d) h_empty).
    destruct (Nat.eq_dec j i) as [->|other]; [rewrite empty; exact I|].
    specialize (slots0 j bound) as (_ & _ & before).
    rewrite cleared, nth_set_nth_other, unchanged in payload |- * by exact other.
    destruct (h_p (nth j (d_h d0) h_empty)) as [[bs|bs|z def|z inf|gz|fd]|]; try exact payload.
    all: intuition.
  - do 8 (split; [assumption|]). exact data.
Qed.
