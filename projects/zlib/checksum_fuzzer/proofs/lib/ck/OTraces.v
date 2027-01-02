(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeAlg.v (lines 44-56 and 60-63) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeHaltsA.v (lines 14-32), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67: their trace-set definitions and lemmas, word for word; the other lemmas are new. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(** * ck/OTraces: trace sets

    A trace set ([TSet]) is a set of finite event traces, the object that
    [Run.run_scfg] observes ([bh_traces]) and that [Equivalence.trace_equiv]
    compares.  The combinators are those of the [ShapeAlg] modules, word for word,
    so a trace set written with either is the same term after unfolding.
    [ends_in S T]: every trace of [T] that ends, ends with an exit whose status
    is in [S], and none ends with a kill ([ShapeHaltsA.ends_in], word for word).

    Image-free.  No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
Import ListNotations.

Definition TSet := list event -> Prop.

Definition t_eq (T T' : TSet) : Prop := forall tr, T tr <-> T' tr.

Lemma t_eq_refl : forall T, t_eq T T. Proof. firstorder. Qed.
Lemma t_eq_sym : forall T T', t_eq T T' -> t_eq T' T. Proof. firstorder. Qed.
Lemma t_eq_trans : forall T1 T2 T3, t_eq T1 T2 -> t_eq T2 T3 -> t_eq T1 T3.
Proof. firstorder. Qed.

(** Only the empty trace. *)
Definition t_nil : TSet := fun tr => tr = [].

(** Emit a block of events, then continue as [T] (prefix-closed). *)
Definition t_emit (evs : list event) (T : TSet) : TSet :=
  fun tr => is_prefix tr evs \/ exists tr', tr = evs ++ tr' /\ T tr'.

(** Either of two trace sets. *)
Definition t_alt2 (A B : TSet) : TSet := fun tr => A tr \/ B tr.

(** Exit with [code], final file system [fs]. *)
Definition t_exit (code : word) (fs : Fs.Fs) : TSet :=
  t_emit [ExitEv code fs] t_nil.

Definition ends_in (S : list word) (T : TSet) : Prop :=
  (forall tr code fs, T (tr ++ [ExitEv code fs]) -> In code S)
  /\ (forall tr sig fs, ~ T (tr ++ [KillEv sig fs])).

Lemma ends_in_t_eq : forall S T T', t_eq T T' -> ends_in S T -> ends_in S T'.
Proof.
  intros S T T' Heq [HE HK]. split.
  - intros tr code fs H. apply (HE tr code fs). apply (proj2 (Heq _)). exact H.
  - intros tr sig fs H. apply (HK tr sig fs). apply (proj2 (Heq _)). exact H.
Qed.

Lemma ends_in_mono : forall S S' T, (forall c, In c S -> In c S') -> ends_in S T -> ends_in S' T.
Proof.
  intros S S' T Hsub [HE HK]. split; [| exact HK].
  intros tr code fs H. exact (Hsub _ (HE tr code fs H)).
Qed.

(** [ends_in] through the combinators. *)

Lemma is_prefix_snoc_inv {A} : forall (l : list A) x evs,
  is_prefix (l ++ [x]) evs -> exists evs', evs = (l ++ [x]) ++ evs'.
Proof.
  induction l as [|y l IH]; intros x evs H; cbn in *.
  - destruct evs as [|e evs]; cbn in H; [contradiction|]. destruct H as [-> _]. exists evs. reflexivity.
  - destruct evs as [|e evs]; cbn in H; [contradiction|]. destruct H as [-> H].
    destruct (IH x evs H) as [evs' ->]. exists evs'. reflexivity.
Qed.

Lemma ends_in_nil : forall S, ends_in S t_nil.
Proof.
  intros S. split.
  - intros tr code fs H. unfold t_nil in H. destruct tr; discriminate H.
  - intros tr sig fs H. unfold t_nil in H. destruct tr; discriminate H.
Qed.

Lemma ends_in_alt2 : forall S A B, ends_in S A -> ends_in S B -> ends_in S (t_alt2 A B).
Proof.
  intros S A B [HA1 HA2] [HB1 HB2]. split.
  - intros tr code fs [H|H]; [exact (HA1 _ _ _ H) | exact (HB1 _ _ _ H)].
  - intros tr sig fs [H|H]; [exact (HA2 _ _ _ H) | exact (HB2 _ _ _ H)].
Qed.

(** A block with no exit and no kill in it keeps [ends_in]. *)
Definition quiet (evs : list event) : Prop :=
  forall e, In e evs -> match e with ExitEv _ _ | KillEv _ _ => False | _ => True end.

Lemma app_snoc_split {A} : forall (evs tr : list A) x tr',
  tr ++ [x] = evs ++ tr' ->
  (exists p, tr' = p ++ [x] /\ tr = evs ++ p) \/ (tr' = [] /\ In x evs).
Proof.
  intros evs tr x tr' E. destruct tr' as [|y tr'] using rev_ind.
  - right. split; [reflexivity|]. rewrite app_nil_r in E. rewrite <- E. apply in_or_app. right. left. reflexivity.
  - left. rewrite app_assoc in E. apply app_inj_tail in E as [E1 E2]. subst y. exists tr'. split; [reflexivity|]. exact E1.
Qed.

Lemma ends_in_emit_quiet : forall S evs T, quiet evs -> ends_in S T -> ends_in S (t_emit evs T).
Proof.
  intros S evs T Hq [HE HK]. split.
  - intros tr code fs [Hp | (tr' & E & HT)].
    + destruct (is_prefix_snoc_inv _ _ _ Hp) as [evs' Ee].
      exfalso. apply (Hq (ExitEv code fs)). rewrite Ee. apply in_or_app. left. apply in_or_app. right. left. reflexivity.
    + destruct (app_snoc_split _ _ _ _ E) as [(p & -> & _) | (-> & Hin)].
      * exact (HE p code fs HT).
      * exfalso. exact (Hq _ Hin).
  - intros tr sig fs [Hp | (tr' & E & HT)].
    + destruct (is_prefix_snoc_inv _ _ _ Hp) as [evs' Ee].
      apply (Hq (KillEv sig fs)). rewrite Ee. apply in_or_app. left. apply in_or_app. right. left. reflexivity.
    + destruct (app_snoc_split _ _ _ _ E) as [(p & -> & _) | (-> & Hin)].
      * exact (HK p sig fs HT).
      * exact (Hq _ Hin).
Qed.

Lemma ends_in_exit : forall S code fs, In code S -> ends_in S (t_exit code fs).
Proof.
  intros S code fs Hin. split.
  - intros tr c fs' [Hp | (tr' & E & HT)].
    + destruct (is_prefix_snoc_inv _ _ _ Hp) as [evs' Ee].
      destruct tr as [|t tr]; cbn in Ee.
      * injection Ee as -> _. exact Hin.
      * injection Ee as _ Ee. destruct tr; discriminate Ee.
    + unfold t_nil in HT. subst tr'. rewrite app_nil_r in E.
      destruct tr as [|t tr]; cbn in E.
      * injection E as -> _. exact Hin.
      * injection E as _ E. destruct tr; discriminate E.
  - intros tr sig fs' [Hp | (tr' & E & HT)].
    + destruct (is_prefix_snoc_inv _ _ _ Hp) as [evs' Ee].
      destruct tr as [|t tr]; cbn in Ee.
      * discriminate Ee.
      * injection Ee as _ Ee. destruct tr; discriminate Ee.
    + unfold t_nil in HT. subst tr'. rewrite app_nil_r in E.
      destruct tr as [|t tr]; cbn in E.
      * discriminate E.
      * injection E as _ E. destruct tr; discriminate E.
Qed.
