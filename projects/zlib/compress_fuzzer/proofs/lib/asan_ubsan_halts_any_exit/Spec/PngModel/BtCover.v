(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** "Symbol [n] sits somewhere in the heap window [lo .. hi]." *)
Definition InHeap (hp : zarr) (lo hi n : Z) : Prop :=
  exists j, lo <= j <= hi /\ hp j = n.

Lemma InHeap_widen : forall hp lo hi hi' n,
  hi <= hi' -> InHeap hp lo hi n -> InHeap hp lo hi' n.
Proof. intros hp lo hi hi' n Hle [j [Hj Heq]]. exists j. split; [lia | exact Heq]. Qed.

(** [t_setlen] writes [tr_dl]; [t_freq] reads [tr_fc].  So [bt_init]'s
    zero-frequency arm cannot change the very predicate the lemma quantifies
    over — which is why the induction below can carry [t_freq t] unchanged. *)
Lemma t_freq_setlen : forall t i v s, t_freq (t_setlen t i v) s = t_freq t s.
Proof. intros. reflexivity. Qed.

(** ** [bt_init] covers every nonzero-frequency symbol

    Three conjuncts, and the middle one is load-bearing: without "the existing
    prefix is untouched" the coverage of the symbol appended on THIS trip cannot
    be carried through the recursive call, because the witness index is only
    valid if nothing later overwrites it.  Stating coverage alone would give an
    unprovable lemma that looks complete — a common trap for
    accumulator lemmas.

    The [0 <= hlen] premise is load-bearing for the same reason:
    the symbol appended on the current trip has witness index
    [hlen + 1], and that is only inside the window [1 .. hlen'] when [hlen] is
    nonnegative.  [lia] reported it as "Cannot find witness", which reads like an
    arithmetic gap and is actually a
    MISSING HYPOTHESIS. *)
Lemma bt_init_covers : forall fuel n elems t hp dep hlen maxc,
  elems - n <= Z.of_nat fuel ->
  0 <= hlen ->
  match bt_init fuel n elems t hp dep hlen maxc with
  | (t', hp', dep', hlen', maxc') =>
      (forall s, n <= s < elems -> t_freq t s <> 0 -> InHeap hp' 1 hlen' s)
      /\ (forall j, 1 <= j <= hlen -> hp' j = hp j)
      /\ hlen <= hlen'
  end.
Proof.
  induction fuel as [|f IH]; intros n elems t hp dep hlen maxc Hf Hh.
  - (* NOT [repeat split]: it closes the middle conjunct itself here, because
       [hp' = hp] makes the body a reflexivity and [constructor] intros first.
       An explicit split keeps the goal count equal to the conjunct count. *)
    cbn [bt_init]. split; [| split].
    + intros s Hs Hfr. cbn in Hf. lia.
    + intros j Hj. reflexivity.
    + lia.
  - cbn [bt_init].
    destruct (Z.leb elems n) eqn:Eend.
    + apply Z.leb_le in Eend. split; [| split].
      * intros s Hs Hfr. lia.
      * intros j Hj. reflexivity.
      * lia.
    + apply Z.leb_gt in Eend.
      destruct (Z.eqb (t_freq t n) 0) eqn:E0.
      * (* zero frequency: not heaped, and [n] itself cannot be a witness *)
        apply Z.eqb_eq in E0.
        assert (Hf' : elems - (n + 1) <= Z.of_nat f) by lia.
        specialize (IH (n + 1) elems (t_setlen t n 0) hp dep hlen maxc Hf' Hh).
        destruct (bt_init f (n + 1) elems (t_setlen t n 0) hp dep hlen maxc)
          as [[[[t' hp'] dep'] hlen'] maxc'] eqn:Erec.
        destruct IH as [Hcov [Hpre Hmono]].
        split; [| split]; [| exact Hpre | exact Hmono].
        intros s Hs Hfr. destruct (Z.eq_dec s n) as [->|Hne]; [lia|].
        apply Hcov; [lia|]. rewrite t_freq_setlen. exact Hfr.
      * (* nonzero frequency: appended at [hlen+1], and the prefix guarantee of
           the recursive call is what keeps that witness valid *)
        apply Z.eqb_neq in E0.
        assert (Hf' : elems - (n + 1) <= Z.of_nat f) by lia.
        assert (Hh' : 0 <= hlen + 1) by lia.
        specialize (IH (n + 1) elems t (zset hp (hlen + 1) n) (zset dep n 0)
                       (hlen + 1) n Hf' Hh').
        destruct (bt_init f (n + 1) elems t (zset hp (hlen + 1) n) (zset dep n 0)
                          (hlen + 1) n)
          as [[[[t' hp'] dep'] hlen'] maxc'] eqn:Erec.
        destruct IH as [Hcov [Hpre Hmono]].
        split; [| split].
        -- intros s Hs Hfr. destruct (Z.eq_dec s n) as [->|Hne].
           ++ (* the symbol appended on THIS trip.  [1 <= hlen + 1] is exactly
                 what the [0 <= hlen] premise is for — without it this witness
                 index is not in the window and the lemma is unprovable. *)
              exists (hlen + 1). split; [lia|].
              rewrite Hpre by lia. apply zset_same.
           ++ apply Hcov; [lia | exact Hfr].
        -- intros j Hj. rewrite Hpre by lia. apply zset_other. lia.
        -- lia.
Qed.

(** The form a consumer wants: after [bt_init] over [0 .. elems-1], every
    nonzero-frequency symbol is in the live heap. *)
Corollary bt_init_covers_all : forall elems t hp dep maxc,
  0 <= elems ->
  match bt_init (Z.to_nat elems) 0 elems t hp dep 0 maxc with
  | (_, hp', _, hlen', _) =>
      forall s, 0 <= s < elems -> t_freq t s <> 0 -> InHeap hp' 1 hlen' s
  end.
Proof.
  intros elems t hp dep maxc He.
  assert (Hf : elems - 0 <= Z.of_nat (Z.to_nat elems))
    by (rewrite Z2Nat.id by lia; lia).
  assert (Hh : 0 <= 0) by lia.
  pose proof (bt_init_covers (Z.to_nat elems) 0 elems t hp dep 0 maxc Hf Hh) as H.
  destruct (bt_init (Z.to_nat elems) 0 elems t hp dep 0 maxc)
    as [[[[t' hp'] dep'] hlen'] maxc'].
  destruct H as [Hcov _]. exact Hcov.
Qed.

(** ** What is left, stated so it can be handed off or costed

    [bt_force2] is the same append-only shape as [bt_init] and would go the same
    way.  The rest — [bt_heapify], [bt_step] — all reduce to ONE fact:

      **[pqdownheap t dep hp hlen k] is a PERMUTATION of [hp] on [1 .. hlen],
        and is the identity outside it.**

    With that, [bt_heapify] preserves the live-heap set by transitivity, and
    [bt_step] moves exactly [heap[SMALLEST]] and the post-[pqdownheap]
    [heap[SMALLEST]] into the parked window while permuting the rest.  Without
    it, none of the three steps can be stated, let alone proved.  I am recording
    it as the single named dependency rather than starting it, because it is a
    genuine data-structure proof and the honest estimate is that it is larger
    than everything in [GenBitlen.v] and this file combined. *)

Print Assumptions InHeap_widen.
Print Assumptions bt_init_covers.
Print Assumptions bt_init_covers_all.
