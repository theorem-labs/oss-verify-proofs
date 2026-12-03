(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 1: GenBitlenModel's
   build_tree safety (bt_safe) reads no gzhead. Each predicate P gets `P (set_gzhead s g) <-> P s`, by unfolding and
               's gzsw rewrite base (spec/zmodel/DeflateGzSw0-4: every model state function commutes with set_gzhead);
   the proof-side step functions GB1 / GB3i get commutation lemmas the same way (gzsolve3). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel BuildTreeModel GenBitlenModel DeflateGzSw0 DeflateGzSw1 DeflateGzSw2
  DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac.
Import ListNotations.
Local Open Scope Z_scope.

(** destruct a pushed pair the predicate's let reads, on both sides *)
Ltac gzm :=
  repeat match goal with
  | |- context [match gzP ?g ?p with (_, _) => _ end] =>
      destruct p; rewrite ?gzsw_gzP_pair; cbv beta iota
  end.

Lemma GB1_gz : forall t MC X h ovf g, GB1 t MC (set_gzhead X g) h ovf = gzP g (GB1 t MC X h ovf).
Proof.
  (*                (      G12,     speed fix): gzsolve3 g's walk (gzwalk: one outermost let / pair match / if per
     step, repeated) spread over sentences, one step on every open goal per sentence, then gzsolve3 g finishes the walk
     and closes (the same steps in the same order; one sentence was 2.0-2.2 s u). A gzsw rewrite_strat pass finds
     nothing to rewrite here (z40), so it is not tried. *)
  intros. cbv beta iota delta [GB1].
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: try progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ]).
  all: gzsolve3 g.
Qed.

Lemma GB3i_gz : forall t MC X bits n h g,
  GB3i t MC (set_gzhead X g) bits n h
  = (set_gzhead (fst (fst (GB3i t MC X bits n h))) g, snd (fst (GB3i t MC X bits n h)), snd (GB3i t MC X bits n h)).
Proof.
  intros. unfold GB3i. cbv zeta.
  change (heap_get (set_gzhead X g) (h - 1)) with (heap_get X (h - 1)).
  destruct (MC <? heap_get X (h - 1)); [reflexivity|].
  change (Len (set_gzhead X g) t (heap_get X (h - 1))) with (Len X t (heap_get X (h - 1))).
  destruct (negb (Len X t (heap_get X (h - 1)) =? bits)); [|reflexivity].
  cbn [fst snd]. autorewrite with gzsw. reflexivity.
Qed.

Lemma gb1_ok_gz : forall t MC f X h ovf g, gb1_ok t MC f (set_gzhead X g) h ovf <-> gb1_ok t MC f X h ovf.
Proof.
  intros t MC f. induction f as [|f IH]; intros X h ovf g; cbn [gb1_ok]; [tauto|].
  rewrite GB1_gz. autorewrite with gzsw. destruct (h <? HEAP_SIZE); [|tauto].
  destruct (GB1 t MC X h ovf) as [X' o']. cbn [gzP fst snd]. rewrite IH. tauto.
Qed.

Lemma gb2_ok_gz : forall ML f X ovf g, gb2_ok ML f (set_gzhead X g) ovf <-> gb2_ok ML f X ovf.
Proof.
  intros ML f. induction f as [|f IH]; intros X ovf g; cbn [gb2_ok]; [tauto|]. cbv zeta.
  autorewrite with gzsw. destruct (0 <? ovf - 2); [rewrite IH|]; tauto.
Qed.

Lemma gb3i_ok_gz : forall t MC f X bits n h g, gb3i_ok t MC f (set_gzhead X g) bits n h <-> gb3i_ok t MC f X bits n h.
Proof.
  intros t MC f. induction f as [|f IH]; intros X bits n h g; cbn [gb3i_ok]; [tauto|].
  rewrite GB3i_gz. autorewrite with gzsw. destruct (negb (n =? 0)); [|tauto].
  destruct (GB3i t MC X bits n h) as [[X' n'] h']. cbn [fst snd]. rewrite IH. tauto.
Qed.

Lemma gb3_ok_gz : forall t MC f X bits h g, gb3_ok t MC f (set_gzhead X g) bits h <-> gb3_ok t MC f X bits h.
Proof.
  intros t MC f. induction f as [|f IH]; intros X bits h g; cbn [gb3_ok]; [tauto|].
  (*                (      G12,     speed fix): the two gzsw rules this goal needs, not the whole base (6.5 s u) *)
  rewrite ?gzsw_bl_count_get, ?gzsw_gen_bitlen_loop3i. destruct (negb (bits =? 0)); [|tauto].
  rewrite gb3i_ok_gz. destruct (gen_bitlen_loop3i 574 X t MC bits (bl_count_get X bits) h) as [X' h'].
  cbn [gzP fst snd]. rewrite IH. tauto.
Qed.

#[export] Hint Rewrite gb1_ok_gz gb2_ok_gz gb3i_ok_gz gb3_ok_gz : gzk.

Lemma bt_safe_gz : forall s t g, bt_safe (set_gzhead s g) t <-> bt_safe s t.
Proof.
  intros s t g. cbv beta delta [bt_safe].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
Qed.
