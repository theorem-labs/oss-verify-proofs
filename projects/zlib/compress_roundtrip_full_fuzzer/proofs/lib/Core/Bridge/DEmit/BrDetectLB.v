(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                         with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrDetect — pair D33 of           [detect_data_type], S5 vs RT.

    Both read only the literal/length tree's frequencies of the bytes
    0..255.  S5 loops 32 + 224 times returning [option Z]; RT loops 33 +
    257 times returning [bool]; each loop is related to the other by
    induction on S5's fuel with RT's fuel at least as large. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Section Detect.
Variable s : ubsan_halts.Z.DeflateState.deflate_state.
Variable lt : PngModel.Trees.Tree.
Hypothesis Hf : forall n, 0 <= n < 256 -> ubsan_halts.Z.DeflateState.Freq s ubsan_halts.Z.DeflateState.TL n =
  PngModel.Trees.t_freq lt n.

Lemma land1_eq : forall m, negb (Z.land m 1 =? 0) = (Z.land m 1 =? 1).
Proof.
  intros m. assert (E : Z.land m 1 = m mod 2) by (apply (Z.land_ones m 1); lia).
  assert (H : 0 <= Z.land m 1 <= 1) by (rewrite E; pose proof (Z.mod_pos_bound m 2); lia).
  destruct (Z.eqb_spec (Z.land m 1) 0), (Z.eqb_spec (Z.land m 1) 1); cbn; lia.
Qed.

Lemma loop1_eq : forall f g n mask, (f <= g)%nat -> 0 <= n -> 32 <= n + Z.of_nat f ->
  ubsan_halts.Z.Trees.detect_loop1 f s n mask = if PngModel.Trees.ddt_block (S g) lt n mask then Some Z_BINARY else
    None.
Proof.
  induction f as [|f IH]; intros g n mask Hfg Hn Hnf.
  - cbn [ubsan_halts.Z.Trees.detect_loop1 PngModel.Trees.ddt_block]. replace (31 <? n) with true by (symmetry; apply
    Z.ltb_lt; lia). reflexivity.
  - destruct g as [|g]; [lia|]. cbn [ubsan_halts.Z.Trees.detect_loop1 PngModel.Trees.ddt_block].
    destruct (Z.leb_spec n 31) as [L|L].
    + replace (31 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite land1_eq. rewrite (Hf n) by lia. unfold PngModel.Trees.t_freq.
      destruct ((Z.land mask 1 =? 1) && negb (PngModel.Trees.tr_fc lt n =? 0)); [reflexivity|].
      apply IH; lia.
    + replace (31 <? n) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma loop2_eq : forall f g n, (f <= g)%nat -> 0 <= n -> 256 <= n + Z.of_nat f ->
  ubsan_halts.Z.Trees.detect_loop2 f s n = if PngModel.Trees.ddt_allow (S g) lt n then Some Z_TEXT else None.
Proof.
  induction f as [|f IH]; intros g n Hfg Hn Hnf.
  - cbn [ubsan_halts.Z.Trees.detect_loop2 PngModel.Trees.ddt_allow]. replace (PngModel.Trees.LITERALS <=? n) with true
    by (symmetry; apply Z.leb_le; unfold PngModel.Trees.LITERALS; lia).
    reflexivity.
  - destruct g as [|g]; [lia|]. cbn [ubsan_halts.Z.Trees.detect_loop2 PngModel.Trees.ddt_allow].
    unfold ubsan_halts.Z.DeflateState.LITERALS, PngModel.Trees.LITERALS.
    destruct (Z.ltb_spec n 256) as [L|L].
    + replace (256 <=? n) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite (Hf n) by lia. unfold PngModel.Trees.t_freq.
      destruct (negb (PngModel.Trees.tr_fc lt n =? 0)); [reflexivity|]. apply IH; lia.
    + replace (256 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma detect_eq : ubsan_halts.Z.Trees.detect_data_type s = PngModel.Trees.detect_data_type lt.
Proof.
  unfold ubsan_halts.Z.Trees.detect_data_type, PngModel.Trees.detect_data_type.
  rewrite (loop1_eq 32 32 0 4093624447) by (cbn; lia).
  destruct (PngModel.Trees.ddt_block 33 lt 0 4093624447); [reflexivity|].
  rewrite (Hf 9), (Hf 10), (Hf 13) by lia. unfold PngModel.Trees.t_freq.
  destruct (negb (PngModel.Trees.tr_fc lt 9 =? 0)); [reflexivity|].
  destruct (negb (PngModel.Trees.tr_fc lt 10 =? 0)); [reflexivity|].
  destruct (negb (PngModel.Trees.tr_fc lt 13 =? 0)); [reflexivity|]. cbn [orb].
  rewrite (loop2_eq 224 256 32) by (cbn; lia).
  change (Z.to_nat PngModel.Trees.LITERALS + 1)%nat with (S 256).
  destruct (PngModel.Trees.ddt_allow (S 256) lt 32); reflexivity.
Qed.

End Detect.

Theorem br_detect_data_type : forall s ts,
  trel s ts -> ubsan_halts.Z.Trees.detect_data_type s = PngModel.Trees.detect_data_type (PngModel.Trees.ts_trees ts
    PngModel.Trees.TK_L).
Proof.
  intros s ts (T1 & _). apply detect_eq. intros n Hn. unfold ubsan_halts.Z.DeflateState.Freq, PngModel.Trees.t_freq. cbn
    [ubsan_halts.Z.DeflateState.tree_fc].
  apply T1. unfold ubsan_halts.Z.DeflateState.HEAP_SIZE. lia.
Qed.

