(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                            with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrInitBlock — pair D4 of           [init_block], S5 vs RT.

    Both clear the frequencies of the [L_CODES] / [D_CODES] / [BL_CODES]
    leaves (S5 with [arr_fill], RT with [tree_zero_freq]), set
    [freq[END_BLOCK] = 1], and zero [opt_len], [static_len], [sym_next],
    [matches].  The internal-node slots above [elems] are left alone on both
    sides. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees
  Core.Spec.PngModel.ZBitsOut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  Shapes                                                                *)
(* ------------------------------------------------------------------------- *)

(** S5's [init_block] as a setter chain, unfolded only down to the setters
    (never through them: the [arr_fill]s must stay folded). *)
Ltac ib_unfold := unfold ubsan_halts.Z.Trees.init_block, ubsan_halts.Z.DeflateState.set_Freq,
  ubsan_halts.Z.DeflateState.set_tree_fc, ubsan_halts.Z.DeflateState.tree_fc; cbv zeta.

Lemma rt_init_block_facts : forall ts,
  let ts' := PngModel.Trees.init_block ts in
  PngModel.Trees.ts_trees ts' PngModel.Trees.TK_L
    = PngModel.Trees.t_setfreq (PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0
      (PngModel.Trees.ts_trees ts PngModel.Trees.TK_L)) PngModel.Trees.END_BLOCK 1
  /\ PngModel.Trees.ts_trees ts' PngModel.Trees.TK_D = PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0
    (PngModel.Trees.ts_trees ts PngModel.Trees.TK_D)
  /\ PngModel.Trees.ts_trees ts' PngModel.Trees.TK_BL = PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES)
    0 (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL)
  /\ PngModel.Trees.ts_maxcode ts' = PngModel.Trees.ts_maxcode ts /\ PngModel.Trees.ts_blcount ts' =
    PngModel.Trees.ts_blcount ts
  /\ PngModel.Trees.ts_heap ts' = PngModel.Trees.ts_heap ts /\ PngModel.Trees.ts_heaplen ts' = PngModel.Trees.ts_heaplen
    ts
  /\ PngModel.Trees.ts_heapmax ts' = PngModel.Trees.ts_heapmax ts /\ PngModel.Trees.ts_depth ts' =
    PngModel.Trees.ts_depth ts
  /\ PngModel.Trees.ts_symbuf ts' = PngModel.Trees.ts_symbuf ts /\ PngModel.Trees.ts_symnext ts' = 0
  /\ PngModel.Trees.ts_optlen ts' = 0 /\ PngModel.Trees.ts_statlen ts' = 0 /\ PngModel.Trees.ts_matches ts' = 0
  /\ PngModel.Trees.ts_bw ts' = PngModel.Trees.ts_bw ts.
Proof.
  intros ts. unfold PngModel.Trees.init_block. cbv zeta.
  cbn [PngModel.Trees.ts_trees PngModel.Trees.ts_maxcode PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
    PngModel.Trees.ts_heaplen PngModel.Trees.ts_heapmax PngModel.Trees.ts_depth
       PngModel.Trees.ts_symbuf PngModel.Trees.ts_symnext PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen
         PngModel.Trees.ts_matches PngModel.Trees.ts_bw
       PngModel.Trees.set_matches PngModel.Trees.set_symnext PngModel.Trees.set_statlen PngModel.Trees.set_optlen
         PngModel.Trees.set_tree PngModel.Trees.set_trees].
  repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Clearing frequencies                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma tzf_fc : forall n i t j,
  PngModel.Trees.tr_fc (PngModel.Trees.tree_zero_freq n i t) j = if (i <=? j) && (j <? i + Z.of_nat n) then 0 else
    PngModel.Trees.tr_fc t j.
Proof.
  induction n as [|n IH]; intros i t j; cbn [PngModel.Trees.tree_zero_freq].
  - replace (i + Z.of_nat 0) with i by lia. destruct (Z.leb_spec i j), (Z.ltb_spec j i); cbn; try lia; reflexivity.
  - rewrite IH. unfold PngModel.Trees.t_setfreq. cbn [PngModel.Trees.tr_fc]. unfold Base.zset.
    destruct (Z.eqb_spec j i) as [->|N].
    + replace ((i + 1 <=? i) && (i <? i + 1 + Z.of_nat n)) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      replace ((i <=? i) && (i <? i + Z.of_nat (S n))) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      reflexivity.
    + replace (i + 1 + Z.of_nat n) with (i + Z.of_nat (S n)) by lia.
      destruct (Z.leb_spec (i + 1) j), (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (S n))); cbn; try lia; reflexivity.
Qed.

Lemma tzf_dl : forall n i t, PngModel.Trees.tr_dl (PngModel.Trees.tree_zero_freq n i t) = PngModel.Trees.tr_dl t.
Proof. induction n as [|n IH]; intros i t; cbn [PngModel.Trees.tree_zero_freq]; [reflexivity|]. rewrite IH. reflexivity.
  Qed.

(** Rewrite with these rather than [unfold t_setfreq; cbn [tr_dl]]: on a
    [tree_zero_freq] argument the latter makes the kernel check at [Qed]
    run for minutes. *)
Lemma tsf_fc : forall t i v, PngModel.Trees.tr_fc (PngModel.Trees.t_setfreq t i v) = Base.zset (PngModel.Trees.tr_fc t)
  i (Base.u16 v).
Proof. reflexivity. Qed.
Lemma tsf_dl : forall t i v, PngModel.Trees.tr_dl (PngModel.Trees.t_setfreq t i v) = PngModel.Trees.tr_dl t.
Proof. reflexivity. Qed.

Lemma fill_rel : forall a t n hi,
  arr_rel a (PngModel.Trees.tr_fc t) 0 hi -> hi <= arr_len a -> 0 <= n ->
  arr_rel (arr_fill a 0 n 0) (PngModel.Trees.tr_fc (PngModel.Trees.tree_zero_freq (Z.to_nat n) 0 t)) 0 hi.
Proof.
  intros a t n hi H Hhi Hn j Hj. rewrite arr_get_fill, tzf_fc. unfold arr_inb.
  rewrite Z2Nat.id by lia. replace (Z.max 0 n) with n by lia.
  destruct (Z.leb_spec 0 j); [|lia]. destruct (Z.ltb_spec j (0 + n)); destruct (Z.ltb_spec j (arr_len a)); cbn; try lia.
  all: first [reflexivity | apply H; exact Hj].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Ltac ib_fields :=
  autorewrite with s5f_matches s5f_sym_next s5f_static_len s5f_opt_len s5f_bl_tree_fc s5f_dyn_dtree_fc s5f_dyn_ltree_fc.

(** S5's [init_block], field by field (each proved by unfolding it down to
    its setters only: the kernel then never has to compare unfolded
    [arr_fill]s, which it cannot do in reasonable time). *)
Lemma ib_s5_fields : forall s,
  let s' := ubsan_halts.Z.Trees.init_block s in
  ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s' = arr_set (arr_fill (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s) 0
    ubsan_halts.Z.DeflateState.L_CODES 0) ubsan_halts.Z.DeflateState.END_BLOCK (wrap16 1)
  /\ ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s' = ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s
  /\ ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s' = arr_fill (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s) 0
    ubsan_halts.Z.DeflateState.D_CODES 0
  /\ ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s' = ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s
  /\ ubsan_halts.Z.DeflateState.ds_bl_tree_fc s' = arr_fill (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s) 0
    ubsan_halts.Z.DeflateState.BL_CODES 0
  /\ ubsan_halts.Z.DeflateState.ds_bl_tree_dl s' = ubsan_halts.Z.DeflateState.ds_bl_tree_dl s
  /\ ubsan_halts.Z.DeflateState.ds_bl_count s' = ubsan_halts.Z.DeflateState.ds_bl_count s /\
    ubsan_halts.Z.DeflateState.ds_heap s' = ubsan_halts.Z.DeflateState.ds_heap s /\ ubsan_halts.Z.DeflateState.ds_depth
    s' = ubsan_halts.Z.DeflateState.ds_depth s
  /\ ubsan_halts.Z.DeflateState.ds_l_max_code s' = ubsan_halts.Z.DeflateState.ds_l_max_code s /\
    ubsan_halts.Z.DeflateState.ds_d_max_code s' = ubsan_halts.Z.DeflateState.ds_d_max_code s
  /\ ubsan_halts.Z.DeflateState.ds_bl_max_code s' = ubsan_halts.Z.DeflateState.ds_bl_max_code s
  /\ ubsan_halts.Z.DeflateState.ds_heap_len s' = ubsan_halts.Z.DeflateState.ds_heap_len s /\
    ubsan_halts.Z.DeflateState.ds_heap_max s' = ubsan_halts.Z.DeflateState.ds_heap_max s
  /\ ubsan_halts.Z.DeflateState.ds_opt_len s' = 0 /\ ubsan_halts.Z.DeflateState.ds_static_len s' = 0 /\
    ubsan_halts.Z.DeflateState.ds_matches s' = 0 /\ ubsan_halts.Z.DeflateState.ds_sym_next s' = 0.
Proof.
  intros s. cbv zeta. ib_unfold. ib_fields.
  repeat (split; [reflexivity|]). reflexivity.
Qed.

Section Pair.
Variables (s : ubsan_halts.Z.DeflateState.deflate_state) (ts : PngModel.Trees.TSt).
Hypothesis H : trel s ts.
Hypothesis Hl : ubsan_halts.Z.TreeModel.tree_lens s.


(* One lemma per conjunct of [trel]: kept separate because the kernel
   checks the whole-goal version far too slowly. *)
Lemma ib_c1 : arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_fc (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_L)) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE.
Proof using s ts H Hl.
  destruct (rt_init_block_facts ts) as (R1 & _). destruct (ib_s5_fields s) as (S1 & _). destruct H as (T1 & _). destruct Hl as (L1 & _).
  rewrite S1, R1, tsf_fc, <- wrap16_u16.
  apply arr_rel_set.
  - apply fill_rel; [exact T1 | unfold ubsan_halts.Z.DeflateState.HEAP_SIZE; lia | unfold PngModel.Trees.L_CODES; lia].
  - rewrite arr_len_fill. unfold ubsan_halts.Z.DeflateState.HEAP_SIZE in *. lia.
Qed.

Lemma ib_c2 : arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_dl (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_L)) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE.
Proof using s ts H.
  destruct (rt_init_block_facts ts) as (R1 & _). destruct (ib_s5_fields s) as (_ & S2 & _). destruct H as (_ & T2 & _).
  rewrite S2, R1, tsf_dl, tzf_dl. exact T2.
Qed.

Lemma ib_c3 : arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_fc (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_D)) 0 (2 * ubsan_halts.Z.DeflateState.D_CODES + 1).
Proof using s ts H Hl.
  destruct (rt_init_block_facts ts) as (_ & R2 & _). destruct (ib_s5_fields s) as (_ & _ & S3 & _). destruct H as (_ & _ & T3 & _).
  destruct Hl as (_ & _ & L3 & _).
  rewrite S3, R2. apply fill_rel; [exact T3 | unfold ubsan_halts.Z.DeflateState.D_CODES; lia | unfold
    PngModel.Trees.D_CODES; lia].
Qed.

Lemma ib_c4 : arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_dl (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_D)) 0 (2 * ubsan_halts.Z.DeflateState.D_CODES + 1).
Proof using s ts H.
  destruct (rt_init_block_facts ts) as (_ & R2 & _). destruct (ib_s5_fields s) as (_ & _ & _ & S4 & _). destruct H as (_ & _ & _ & T4 & _).
  rewrite S4, R2, tzf_dl. exact T4.
Qed.

Lemma ib_c5 : arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_fc (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_fc (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_BL)) 0 (2 * ubsan_halts.Z.DeflateState.BL_CODES + 1).
Proof using s ts H Hl.
  destruct (rt_init_block_facts ts) as (_ & _ & R3 & _). destruct (ib_s5_fields s) as (_ & _ & _ & _ & S5 & _). destruct H as (_ & _ & _ & _ & T5 & _).
  destruct Hl as (_ & _ & _ & _ & L5 & _).
  rewrite S5, R3. apply fill_rel; [exact T5 | unfold ubsan_halts.Z.DeflateState.BL_CODES; lia | unfold
    PngModel.Trees.BL_CODES; lia].
Qed.

Lemma ib_c6 : arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_dl (ubsan_halts.Z.Trees.init_block s))
                      (PngModel.Trees.tr_dl (PngModel.Trees.ts_trees (PngModel.Trees.init_block ts)
                        PngModel.Trees.TK_BL)) 0 (2 * ubsan_halts.Z.DeflateState.BL_CODES + 1).
Proof using s ts H.
  destruct (rt_init_block_facts ts) as (_ & _ & R3 & _). destruct (ib_s5_fields s) as (_ & _ & _ & _ & _ & S6 & _).
  destruct H as (_ & _ & _ & _ & _ & T6 & _).
  rewrite S6, R3, tzf_dl. exact T6.
Qed.

Lemma ib_rest :
  arr_rel (ubsan_halts.Z.DeflateState.ds_bl_count (ubsan_halts.Z.Trees.init_block s)) (PngModel.Trees.ts_blcount
    (PngModel.Trees.init_block ts)) 0 (ubsan_halts.Z.DeflateState.MAX_BITS + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_heap (ubsan_halts.Z.Trees.init_block s)) (PngModel.Trees.ts_heap
    (PngModel.Trees.init_block ts)) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_depth (ubsan_halts.Z.Trees.init_block s)) (PngModel.Trees.ts_depth
    (PngModel.Trees.init_block ts)) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ ubsan_halts.Z.DeflateState.ds_l_max_code (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_maxcode
    (PngModel.Trees.init_block ts) PngModel.Trees.TK_L
  /\ ubsan_halts.Z.DeflateState.ds_d_max_code (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_maxcode
    (PngModel.Trees.init_block ts) PngModel.Trees.TK_D
  /\ ubsan_halts.Z.DeflateState.ds_bl_max_code (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_maxcode
    (PngModel.Trees.init_block ts) PngModel.Trees.TK_BL
  /\ ubsan_halts.Z.DeflateState.ds_heap_len (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_heaplen
    (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_heap_max (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_heapmax
    (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_opt_len (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_optlen
    (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_static_len (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_statlen
    (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_matches (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_matches
    (PngModel.Trees.init_block ts).
Proof using s ts H.
  destruct (rt_init_block_facts ts) as (_ & _ & _ & R4 & R5 & R6 & R7 & R8 & R9 & _ & _ & R12 & R13 & R14 & _).
  destruct (ib_s5_fields s) as (_ & _ & _ & _ & _ & _ & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & _).
  destruct H as (_ & _ & _ & _ & _ & _ & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & _).
  rewrite S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17, R4, R5, R6, R7, R8, R12, R13, R14.
  exact (conj T7 (conj T8 (conj T9 (conj T10 (conj T11 (conj T12 (conj T13 (conj T14
          (conj eq_refl (conj eq_refl eq_refl)))))))))).
Qed.

End Pair.

Theorem br_init_block : forall s ts,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s ->
  trel (ubsan_halts.Z.Trees.init_block s) (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_symnext
    (PngModel.Trees.init_block ts)
  /\ PngModel.Trees.ts_symnext (PngModel.Trees.init_block ts) = 0
  /\ PngModel.Trees.ts_symbuf (PngModel.Trees.init_block ts) = PngModel.Trees.ts_symbuf ts /\ PngModel.Trees.ts_bw
    (PngModel.Trees.init_block ts) = PngModel.Trees.ts_bw ts.
Proof.
  intros s ts H Hl.
  destruct (rt_init_block_facts ts) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & R11 & _ & _ & _ & R15).
  destruct (ib_s5_fields s) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S18).
  split; [|split; [rewrite S18, R11; reflexivity | split; [exact R11 | split; [exact R10 | exact R15]]]].
  exact (conj (ib_c1 s ts H Hl) (conj (ib_c2 s ts H) (conj (ib_c3 s ts H Hl) (conj (ib_c4 s ts H)
          (conj (ib_c5 s ts H Hl) (conj (ib_c6 s ts H) (ib_rest s ts H))))))).
Qed.

