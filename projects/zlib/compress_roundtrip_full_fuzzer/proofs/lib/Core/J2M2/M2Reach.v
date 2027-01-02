(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Reach — the positions a hash chain can reach (J2-M2, RT side;             ,           )

    [ChainInv]'s inserted set [Ins] only has to contain what the chains reach: the non-NIL head entries, and the
    prev links of reached positions above the window floor.  [Reach] is that least set.  It is a valid [Ins]
    whenever any [Ins] is ([chaininv_reach]), it lies inside every valid [Ins] ([reach_sub]), and a higher
    [strstart] over the same arrays reaches no more ([reach_mono]).  M2's short walk uses it to re-choose the
    inserted set after a trip that inserts nothing, so the parked inserts stay above it ([SwPend.pend_ok]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwInv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Inductive Reach (g : DeflGeom) (P H : zarr) (ss : Z) : Z -> Prop :=
| rch_head : forall h, 0 <= h < dg_hash_size g -> H h <> NIL -> Reach g P H ss (H h)
| rch_prev : forall p, Reach g P H ss p -> flr g ss < p -> p <= ss -> flr g ss < P (idx g p) ->
             Reach g P H ss (P (idx g p)).

Lemma reach_sub : forall g w P H ss la Ins, ChainInv g w P H ss la Ins ->
  forall p, Reach g P H ss p -> Ins p.
Proof.
  intros g w P H ss la Ins HC p R.
  destruct HC as [Hlo Hhi Hfill Hhead Hh3 Hprev Hphi].
  induction R as [h Hh Hn | p R IH Hf1 Hle Hf2].
  - destruct (Hhead h Hh) as [E | (I & _)]; [exfalso; exact (Hn E) | exact I].
  - exact (proj1 (Hprev p IH Hf1 Hle Hf2)).
Qed.

Lemma chaininv_reach : forall g w P H ss la Ins, ChainInv g w P H ss la Ins ->
  ChainInv g w P H ss la (Reach g P H ss).
Proof.
  intros g w P H ss la Ins HC.
  pose proof (reach_sub g w P H ss la Ins HC) as Hsub.
  destruct HC as [Hlo Hhi Hfill Hhead Hh3 Hprev Hphi].
  constructor.
  - intros p R. exact (Hlo p (Hsub p R)).
  - intros p R. exact (Hhi p (Hsub p R)).
  - intros p R. exact (Hfill p (Hsub p R)).
  - intros h Hh. destruct (Z.eq_dec (H h) NIL) as [E|E]; [left; exact E|].
    right. destruct (Hhead h Hh) as [E'|(_ & Hle)]; [exfalso; exact (E E')|].
    split; [exact (rch_head g P H ss h Hh E) | exact Hle].
  - exact Hh3.
  - intros p R Hf1 Hle Hf2. destruct (Hprev p (Hsub p R) Hf1 Hle Hf2) as (_ & Hlt & Heq).
    split; [exact (rch_prev g P H ss p R Hf1 Hle Hf2)|]. split; assumption.
  - intros p R. exact (Hphi p (Hsub p R)).
Qed.

Lemma flr_mono : forall g a b, a <= b -> flr g a <= flr g b.
Proof. intros g a b Hab. unfold flr. lia. Qed.

Lemma reach_mono : forall g w P H ss la Ins ss', ChainInv g w P H ss la Ins -> ss <= ss' ->
  forall p, Reach g P H ss' p -> Reach g P H ss p.
Proof.
  intros g w P H ss la Ins ss' HC Hss p R.
  pose proof (reach_sub g w P H ss la Ins HC) as Hsub.
  pose proof HC as [_ Hhi _ _ _ _ _].
  pose proof (flr_mono g ss ss' Hss) as Hfm.
  induction R as [h Hh Hn | p R IH Hf1 Hle Hf2].
  - exact (rch_head g P H ss h Hh Hn).
  - apply rch_prev; [exact IH | lia | exact (Hhi p (Hsub p IH)) | lia].
Qed.

(** At the walk's level. *)
Definition reach_of (g : DeflGeom) (l : LSt) : Z -> Prop := Reach g (ls_prev l) (ls_head l) (ls_strstart l).

Lemma chaincl_reach : forall g Ins l, ChainCl g Ins l -> ChainCl g (reach_of g l) l.
Proof.
  intros g Ins l [HC Hhi H0 Hs]. constructor; [| | exact H0 | exact Hs].
  - exact (chaininv_reach _ _ _ _ _ _ _ HC).
  - intros p R. exact (Hhi p (reach_sub _ _ _ _ _ _ _ HC p R)).
Qed.

Lemma dsinv_reach : forall g wrap slid Ins toks s, DsInv g wrap slid Ins toks s ->
  DsInv g wrap slid (reach_of g (d_ls s)) toks s.
Proof.
  intros g wrap slid Ins toks s HI.
  destruct HI as [Hc Hw Hwi Hck Hch Hb Hf He Hr Hbb Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  constructor; try assumption.
  exact (chaincl_reach _ _ _ Hch).
Qed.

Lemma reach_of_sub : forall g Ins l, ChainCl g Ins l -> forall p, reach_of g l p -> Ins p.
Proof. intros g Ins l [HC _ _ _] p R. exact (reach_sub _ _ _ _ _ _ _ HC p R). Qed.

(** One more [strstart] over the same arrays reaches no more. *)
Lemma reach_of_step : forall g Ins l l', ChainCl g Ins l ->
  ls_prev l' = ls_prev l -> ls_head l' = ls_head l -> ls_strstart l <= ls_strstart l' ->
  forall p, reach_of g l' p -> Ins p.
Proof.
  intros g Ins l l' [HC _ _ _] Ep Eh Hss p R.
  unfold reach_of in R. rewrite Ep, Eh in R.
  exact (reach_sub _ _ _ _ _ _ _ HC p (reach_mono _ _ _ _ _ _ _ _ HC Hss p R)).
Qed.
