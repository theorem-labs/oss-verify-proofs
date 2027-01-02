(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.MrsKeepA — the one lps fact MRS r2's SH2 preservation needs (      ,           ).  NEW.
    JInstS r2's SH2 relates region_free over vm_noaccess on shadow-map ranges.  Every no-access change at the
    allocator's nodes subtracts a range DISJOINT from both shadow windows (a refill's rw MAP_FIXED inside the primary, a
    chunk munmap of the chunk), and subtracting a range disjoint from [a, a+n) leaves region_free over [a, a+n)
    unchanged:
    - [region_free_subtract_disjoint]: region_free (maps_subtract l lo hi) a n = region_free l a n. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
Import ListNotations.
Open Scope Z_scope.

Lemma mk_u64 : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
Qed.

Lemma mk_word_range : forall (w : word), 0 <= bv_unsigned w < 2 ^ 64.
Proof.
  intro w. pose proof (bv_unsigned_in_range 64 w) as H. change (bv_modulus 64) with (2 ^ 64) in H. exact H.
Qed.

Lemma region_free_app : forall l1 l2 a n, region_free (l1 ++ l2) a n = region_free l1 a n && region_free l2 a n.
Proof.
  induction l1 as [|[b s] r IH]; intros l2 a n; [reflexivity|]. cbn [app region_free]. rewrite IH.
  apply andb_assoc.
Qed.

(* the region must be NONEMPTY: iv_overlap counts an empty [a, a) strictly inside an entry as overlapping, while the
   entry's pieces around [lo, hi) may miss it (found by the build,       ) *)
Lemma iv_subtract_free : forall c sz (a n : word) lo hi, 0 <= lo -> lo <= hi -> hi < 2 ^ 64 -> 0 < bv_unsigned n ->
  (bv_unsigned a + bv_unsigned n <= lo \/ hi <= bv_unsigned a) ->
  region_free (iv_subtract c sz lo hi) a n = negb (iv_overlap a n c sz).
Proof.
  intros c sz a n lo hi H0 H1 H2 HN HD.
  pose proof (mk_word_range c) as Hc. pose proof (mk_word_range sz) as Hs.
  pose proof (mk_word_range a) as Ha. pose proof (mk_word_range n) as Hn.
  unfold iv_subtract. cbv zeta.
  destruct (Z.ltb_spec (bv_unsigned c) lo) as [E1|E1];
    destruct (Z.ltb_spec hi (bv_unsigned c + bv_unsigned sz)) as [E2|E2];
    cbn [app region_free]; unfold iv_overlap;
    rewrite ?mk_u64 by lia;
    repeat match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end;
    cbn [negb andb]; first [reflexivity | exfalso; lia].
Qed.

Theorem region_free_subtract_disjoint : forall l (a n : word) lo hi, 0 <= lo -> lo <= hi -> hi < 2 ^ 64 ->
  0 < bv_unsigned n -> (bv_unsigned a + bv_unsigned n <= lo \/ hi <= bv_unsigned a) ->
  region_free (maps_subtract l lo hi) a n = region_free l a n.
Proof.
  induction l as [|[c sz] r IH]; intros a n lo hi H0 H1 H2 HN HD; [reflexivity|].
  cbn [maps_subtract region_free]. rewrite region_free_app, (iv_subtract_free c sz a n lo hi H0 H1 H2 HN HD).
  rewrite (IH a n lo hi H0 H1 H2 HN HD). reflexivity.
Qed.
