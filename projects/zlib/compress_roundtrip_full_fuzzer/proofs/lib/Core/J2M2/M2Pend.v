(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Pend — the walk invariant "up to pending inserts" (J2-M2, RT side;             ,           )

                's finding (      ): RT's tail ([ds_tail _ _ true]) leaves [insert = min strstart 2], and stored mode
    grows [insert]; zlib re-inserts those positions at the next fill.  SwChain's [ChainCl] has [cc_ins0 : insert = 0],
    so [DsInv] is false between calls after any flush marker.  The between-call form (            's choice, note
           item 4):

      [DsInv .. (ins_view t) /\ pend_ok Ins t]

    - [ins_view] zeroes [insert].  Only [cc_ins0] and [SyncOK] read [insert] (SwChain.v / SwTally.v), so every other
      clause and lemma of [DsInv] applies to the view unchanged.
    - [pend_ok]: [0 <= insert <= strstart], and every inserted position lies below [strstart - insert] (the positions
      the next fill re-inserts are not in the chain yet, so the re-insert never links a position to itself).

    PROVED here: with [insert = 0] the two forms agree ([pend_of_dsinv], [dsinv_of_pend]); the tail's insert setting
    gives the form from [DsInv] at no lookahead ([tail_pend], via ChainInv's [ci_ins_fill]); Z_FULL_FLUSH's
    [clear_hash] keeps it ([pend_clear_hash]); its reset with no lookahead gives plain [DsInv] with no inserted
    position ([pend_full_reset]); the view commutes with the writes that leave [d_ls] alone ([ins_view_ts],
    [ins_view_strm]).  The next call's first fill drains the parked inserts:             's SwPend.[fill_pend].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwTally Core.SwChain
  Core.SwInv Core.SwPend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Reset.
Local Open Scope Z_scope.

(** ** 1. The view and the side condition: [ins_view], [pend_ok] and [ins_view_id] are             's SwPend
    (        ,       ; the same text as             's        item 4), whose [fill_pend] drains the parked inserts
    at the next call's first fill. *)

(** The between-call walk invariant. *)
Definition DsInvP (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (t : DSt) : Prop :=
  DsInv g wrap slid Ins toks (ins_view t) /\ pend_ok Ins t.

(** ** 2. Record facts *)

Lemma setL_insert_insert : forall a b l, setL_insert a (setL_insert b l) = setL_insert a l.
Proof. intros a b []. reflexivity. Qed.

Lemma setD_ls_ls : forall a b t, setD_ls a (setD_ls b t) = setD_ls a t.
Proof. intros a b []. reflexivity. Qed.

Lemma setD_ls_eta : forall t, setD_ls (d_ls t) t = t.
Proof. intros []. reflexivity. Qed.

Lemma ins_view_ls : forall t, d_ls (ins_view t) = setL_insert 0 (d_ls t).
Proof. intros []. reflexivity. Qed.

Lemma ins_view_ts : forall x t, ins_view (setD_ts x t) = setD_ts x (ins_view t).
Proof. intros x []. reflexivity. Qed.

Lemma ins_view_strm : forall x t, ins_view (setD_strm x t) = setD_strm x (ins_view t).
Proof. intros x []. reflexivity. Qed.

Lemma ins_view_status : forall x t, ins_view (setD_status x t) = setD_status x (ins_view t).
Proof. intros x []. reflexivity. Qed.

Lemma ins_view_lastflush : forall x t, ins_view (setD_lastflush x t) = setD_lastflush x (ins_view t).
Proof. intros x []. reflexivity. Qed.

Lemma ins_view_set_insert : forall k t, ins_view (setD_ls (setL_insert k (d_ls t)) t) = ins_view t.
Proof. intros k []. reflexivity. Qed.

(** ** 3. With no pending insert the two forms agree *)

Lemma pend_of_dsinv : forall g wrap slid Ins toks t,
  DsInv g wrap slid Ins toks t -> DsInvP g wrap slid Ins toks t.
Proof.
  intros g wrap slid Ins toks t H.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ H)) as H0.
  pose proof (cc_hi _ _ _ (di_chain _ _ _ _ _ _ H)) as Hhi.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ H)) as Hss.
  split; [rewrite (ins_view_id _ H0); exact H|].
  unfold pend_ok. rewrite H0. split; [lia|]. intros p Hp. specialize (Hhi p Hp). lia.
Qed.

Lemma dsinv_of_pend : forall g wrap slid Ins toks t,
  DsInvP g wrap slid Ins toks t -> ls_insert (d_ls t) = 0 -> DsInv g wrap slid Ins toks t.
Proof. intros g wrap slid Ins toks t [H _] H0. rewrite (ins_view_id _ H0) in H. exact H. Qed.

(** ** 4. RT's tail: [insert := min strstart 2] at no lookahead *)

Theorem tail_pend : forall g wrap slid Ins toks t k,
  DsInv g wrap slid Ins toks t -> ls_lookahead (d_ls t) = 0 ->
  0 <= k -> k <= ls_strstart (d_ls t) -> k <= MIN_MATCH - 1 ->
  DsInvP g wrap slid Ins toks (setD_ls (setL_insert k (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t k H Hla Hk0 Hks Hk2.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ H)) as H0.
  destruct (cc_inv _ _ _ (di_chain _ _ _ _ _ _ H)) as [_ _ Hfill _ _ _ _].
  split.
  - rewrite ins_view_set_insert, (ins_view_id _ H0). exact H.
  - unfold pend_ok. cbn [d_ls setD_ls ls_insert ls_strstart setL_insert]. split; [lia|].
    intros p Hp. specialize (Hfill p Hp). rewrite Hla in Hfill. unfold MIN_MATCH in Hk2. lia.
Qed.

(** The tail's own insert value. *)
Definition tail_insert (l : LSt) : Z :=
  if Z.ltb (ls_strstart l) (MIN_MATCH - 1) then ls_strstart l else MIN_MATCH - 1.

Corollary tail_pend_rt : forall g wrap slid Ins toks t,
  DsInv g wrap slid Ins toks t -> ls_lookahead (d_ls t) = 0 ->
  DsInvP g wrap slid Ins toks (setD_ls (setL_insert (tail_insert (d_ls t)) (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t H Hla.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ H)) as Hss.
  apply (tail_pend g wrap slid Ins toks t _ H Hla); unfold tail_insert, MIN_MATCH in *;
    destruct (Z.ltb_spec (ls_strstart (d_ls t)) (3 - 1)); lia.
Qed.

(** ** 5. Z_FULL_FLUSH's history reset *)

Lemma clear_hash_insert : forall g k l, clear_hash g (setL_insert k l) = setL_insert k (clear_hash g l).
Proof. intros g k []. reflexivity. Qed.

Lemma clear_hash_insert_ls : forall g l, ls_insert (clear_hash g l) = ls_insert l.
Proof. intros g []. reflexivity. Qed.

Lemma clear_hash_strstart_ls : forall g l, ls_strstart (clear_hash g l) = ls_strstart l.
Proof. intros g []. reflexivity. Qed.

Lemma ins_view_clear_hash : forall g t,
  ins_view (setD_ls (clear_hash g (d_ls t)) t) = setD_ls (clear_hash g (d_ls (ins_view t))) (ins_view t).
Proof. intros g []. reflexivity. Qed.

Theorem pend_clear_hash : forall g wrap slid Ins toks t,
  DsInvP g wrap slid Ins toks t -> DsInvP g wrap slid Ins toks (setD_ls (clear_hash g (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t [H P]. split.
  - rewrite ins_view_clear_hash. exact (dsinv_clear_hash _ _ _ _ _ _ H).
  - unfold pend_ok in *. cbn [d_ls setD_ls]. rewrite clear_hash_insert_ls, clear_hash_strstart_ls. exact P.
Qed.

Lemma full_reset_view : forall g t, full_reset g (d_ls (ins_view t)) = full_reset g (d_ls t).
Proof. intros g []. reflexivity. Qed.

Lemma full_reset_insert : forall g l, ls_insert (full_reset g l) = 0.
Proof. intros g []. reflexivity. Qed.

(** With no lookahead, the reset leaves no pending insert and no inserted position: plain [DsInv], so also
    [DsInvP] ([pend_of_dsinv]). *)
Theorem pend_full_reset : forall g wrap slid Ins t,
  DsInvP g wrap slid Ins [] t ->
  ls_lookahead (d_ls t) = 0 -> ls_matchavail (d_ls t) = 0 ->
  DsInv g wrap (slid + ls_strstart (d_ls t)) (fun _ => False) [] (setD_ls (full_reset g (d_ls t)) t).
Proof.
  intros g wrap slid Ins t [H _] Hla Hma.
  exact (dsinv_full_reset g wrap slid Ins (ins_view t) H Hla Hma).
Qed.
