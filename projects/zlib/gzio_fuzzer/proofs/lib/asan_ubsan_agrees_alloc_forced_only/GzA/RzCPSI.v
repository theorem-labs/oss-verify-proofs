(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import RzCPS.
Import ListNotations.

(* ------------------------------------------------------------------------- *)
(* Trace-set facts                                                           *)
(* ------------------------------------------------------------------------- *)




Lemma t_alt_ext : forall {I : Type} (T T' : I -> TSet), (forall i, t_eq (T i) (T' i)) -> t_eq (t_alt T) (t_alt T').
Proof.
  intros I T T' H tr. unfold t_alt. split; intros [i Hi]; exists i; apply (H i); exact Hi.
Qed.

(** Re-indexing along a surjection: the union over [I] of [T (f i)] is the union over [J] of [T]. *)

Lemma t_emit_alt : forall {I : Type} (i0 : I) evs (T : I -> TSet),
  t_eq (t_emit evs (t_alt T)) (t_alt (fun i => t_emit evs (T i))).
Proof.
  intros I i0 evs T tr. unfold t_emit, t_alt. split.
  - intros [Hp | (tr' & -> & i & Hi)]; [exists i0; left; exact Hp| exists i; right; exists tr'; split; [reflexivity| exact Hi]].
  - intros (i & [Hp | (tr' & -> & Hi)]); [left; exact Hp| right; exists tr'; split; [reflexivity| exists i; exact Hi]].
Qed.

(** The empty word and a word whose head is [false] take the same branch at a trap. *)
Definition hd_bit (w : list bool) : bool := hd false w.

(* ------------------------------------------------------------------------- *)
(* The indexed cps                                                           *)
(* ------------------------------------------------------------------------- *)

Section RzCPSI.
Variable segs : list Segment.

(** A config realizes one trace set at most (both are its observed traces, AS/SpinAlg's [srealizes_obs_iff]). *)
Lemma realizes_det : forall c A B, realizes segs c A -> realizes segs c B -> t_eq A B.
Proof.
  intros c A B HA HB tr.
  rewrite <- (srealizes_obs_iff segs c A (srealizes_of_realizes segs c A HA) tr).
  exact (srealizes_obs_iff segs c B (srealizes_of_realizes segs c B HB) tr).
Qed.

Lemma rz_det : forall c A B, rz segs c A -> rz segs c B -> t_eq A B.
Proof.
  intros c A B HA HB tr. specialize (HA [] tail_ok_nil). specialize (HB [] tail_ok_nil).
  rewrite <- (srealizes_obs_iff (segs ++ []) _ A (srealizes_of_realizes (segs ++ []) _ A HA) tr).
  exact (srealizes_obs_iff (segs ++ []) _ B (srealizes_of_realizes (segs ++ []) _ B HB) tr).
Qed.

(** One continuation per outcome index; every index is reached from every [P]-config. *)
Definition cpsI {I : Type} (P : config -> Prop) (Q : I -> config -> Prop) : Prop :=
  forall (T : I -> TSet) c, P c -> (forall i c', Q i c' -> rz segs c' (T i)) -> rz segs c (t_alt T).


(** [cps] is the one-index case. *)
Lemma cpsI_of_cps : forall P Q, cps segs P Q -> cpsI P (fun _ : unit => Q).
Proof.
  intros P Q H T c HP Hk. apply (rz_conseq' segs c (T tt)); [| apply t_eq_sym, t_alt_unit].
  exact (H (T tt) c HP (Hk tt)).
Qed.

(** ... and every [cpsI] with an inhabited index type and one target for all indices is a [cps]. *)

(** [cps2] is the two-index case ([true]: the first target). *)


Lemma cpsI_conseq : forall {I} (P P' : config -> Prop) (Q Q' : I -> config -> Prop),
  cpsI P Q -> (forall c, P' c -> P c) -> (forall i c, Q i c -> Q' i c) -> cpsI P' Q'.
Proof. intros I P P' Q Q' H HP HQ T c HP' Hk. apply (H T c (HP c HP')). intros i c' Hq. exact (Hk i c' (HQ i c' Hq)). Qed.

(** A single-continuation stretch before an indexed one: the continuation [t_alt T] is the same for every
    middle config. *)
Lemma cps_cpsI : forall {I} (P Q : config -> Prop) (R : I -> config -> Prop), cps segs P Q -> cpsI Q R -> cpsI P R.
Proof. intros I P Q R H1 H2 T c HP Hk. apply (H1 (t_alt T) c HP). intros c' Hq. exact (H2 T c' Hq Hk). Qed.

(** A single-continuation stretch after each index (a segment with no refusable trap). *)

(** Events after the indexed stretch, the same for every index (an inhabited index type). *)

(** Two indexed stretches in sequence: the pair of indices.  Every pair is reached: the first index from every
    [P]-config, the second from every config the first stretch ends in. *)

(** Re-indexing along a surjection (from words to the outcomes they give, for example). *)

(** An indexed stretch whose targets are indexed by a function of the index: union over the image. *)

(* ------------------------------------------------------------------------- *)
(* Word-indexed stretches                                                    *)
(* ------------------------------------------------------------------------- *)

(** A refusable trap ([cps2]: the refused branch first) and, after each branch, an indexed stretch: the index is
    the branch bit and the index of what follows.  (A refusal word [w] reads as the pair [(hd_bit w, tl w)], a
    surjection onto [bool * list bool]: [cpsI_surj] / [word_split_surj].) *)

(** An index component the stretch does not read (a trap that cannot refuse on this path, or a bit already
    spent): every value of it reaches the same targets, so their continuations agree ([realizes_det]). *)

(** A word read as its first bit and the rest. *)

(** A trap that cannot refuse here: no bit (the word goes on unchanged). *)

(* ------------------------------------------------------------------------- *)
(* Pulling an index back along a surjection                                  *)
(* ------------------------------------------------------------------------- *)

(** A config every target of whose family it realizes realizes their union, when the family is not empty. *)
Lemma realizes_alt_fiber : forall {I} (P : I -> Prop) (T : I -> TSet) c i0, P i0 ->
  (forall i, P i -> rz segs c (T i)) -> rz segs c (fun tr => exists i, P i /\ T i tr).
Proof.
  intros I P T c i0 Hi0 H. apply (rz_conseq' segs c (T i0)); [exact (H i0 Hi0)|]. intros tr. split.
  - intros Ht. exists i0. split; [exact Hi0| exact Ht].
  - intros (i & Hi & Ht). exact (proj1 (rz_det c (T i) (T i0) (H i Hi) (H i0 Hi0) tr) Ht).
Qed.

(** The converse of [cpsI_surj]: an index over [J] pulls back along a surjection [f : I -> J].  The targets of
    the indices that [f] sends to one [j] are realized by the same configs, so they agree ([realizes_det]).  This
    turns a walk indexed by bits ([cpsI_bit]: [bool * I]) into one indexed by words, along
    [fun w => (hd_bit w, tl w)] ([word_split_surj]); a single-continuation tail ([cpsI_of_cps]) into one indexed by
    the unread rest of the word, along [fun _ => tt]. *)
Lemma cpsI_pull : forall {I J} (f : I -> J) (P : config -> Prop) (Q : J -> config -> Prop),
  (forall j, exists i, f i = j) -> cpsI P Q -> cpsI P (fun i => Q (f i)).
Proof.
  intros I J f P Q Hs H T c HP Hk.
  apply (rz_conseq' segs c (t_alt (fun j => fun tr => exists i, f i = j /\ T i tr))).
  - apply (H _ c HP). intros j c' Hq. destruct (Hs j) as [i0 Hi0].
    apply (realizes_alt_fiber (fun i => f i = j) T c' i0 Hi0). intros i Hi. apply Hk. rewrite Hi. exact Hq.
  - intros tr. unfold t_alt. split.
    + intros (j & i & _ & Ht). exists i. exact Ht.
    + intros (i & Ht). exists (f i), i. split; [reflexivity| exact Ht].
Qed.

(** A refusable trap read off a word: [cpsI_bit], pulled back along the word's first bit and the rest. *)

(** A single-continuation stretch at the end of a word-indexed walk: the rest of the word is not read. *)
Lemma cpsI_word_end : forall (P Q : config -> Prop), cps segs P Q -> cpsI P (fun _ : list bool => Q).
Proof.
  intros P Q H. apply (cpsI_pull (fun _ : list bool => tt) P (fun _ : unit => Q)); [| exact (cpsI_of_cps P Q H)].
  intros []. exists []. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* Indexed stretches that emit events                                        *)
(* ------------------------------------------------------------------------- *)

(** [cpsE] with one continuation and one event list per index: every [P]-config realizes the union over the
    indices of [evs i] followed by [T i]. *)
Definition cpsIE {I : Type} (P : config -> Prop) (evs : I -> list event) (Q : I -> config -> Prop) : Prop :=
  forall (T : I -> TSet) c, P c -> (forall i c', Q i c' -> rz segs c' (T i)) ->
    rz segs c (t_alt (fun i => t_emit (evs i) (T i))).


(** An indexed stretch, then per index a [cpsE] whose events depend on the index. *)

Lemma cps_cpsIE : forall {I} (P Q : config -> Prop) (R : I -> config -> Prop) evs,
  cps segs P Q -> cpsIE Q evs R -> cpsIE P evs R.
Proof. intros I P Q R evs H1 H2 T c HP Hk. apply (H1 _ c HP). intros c' Hq. exact (H2 T c' Hq Hk). Qed.

Lemma cpsIE_cps : forall {I} (P : config -> Prop) (Q R : I -> config -> Prop) evs,
  cpsIE P evs Q -> (forall i, cps segs (Q i) (R i)) -> cpsIE P evs R.
Proof. intros I P Q R evs H1 H2 T c HP Hk. apply (H1 T c HP). intros i c' Hq. exact (H2 i (T i) c' Hq (Hk i)). Qed.


(** The same events before an indexed stretch (an inhabited index type). *)

(** Two indexed stretches in sequence, the second's events after the first's (an inhabited second index). *)
Lemma cpsIE_seq : forall {I J} (j0 : J) (P : config -> Prop) (Q : I -> config -> Prop) (R : I -> J -> config -> Prop)
    (evs : I -> list event) (evs2 : I -> J -> list event),
  cpsIE P evs Q -> (forall i, cpsIE (Q i) (evs2 i) (R i)) ->
  cpsIE P (fun p : I * J => evs (fst p) ++ evs2 (fst p) (snd p)) (fun p => R (fst p) (snd p)).
Proof.
  intros I J j0 P Q R evs evs2 H1 H2 T c HP Hk.
  apply (rz_conseq' segs c (t_alt (fun i => t_emit (evs i) (t_alt (fun j => t_emit (evs2 i j) (T (i, j))))))).
  - apply (H1 _ c HP). intros i c' Hq. apply (H2 i (fun j => T (i, j)) c' Hq). intros j c'' Hr. exact (Hk (i, j) c'' Hr).
  - intros tr. split.
    + intros (i & Ht). destruct (proj1 (t_emit_alt j0 (evs i) (fun j => t_emit (evs2 i j) (T (i, j))) tr) Ht) as (j & Hj).
      exists (i, j). cbn [fst snd]. exact (proj2 (t_emit_app (evs i) (evs2 i j) (T (i, j)) tr) Hj).
    + intros ([i j] & Ht). cbn [fst snd] in Ht. exists i.
      apply (proj2 (t_emit_alt j0 (evs i) (fun j => t_emit (evs2 i j) (T (i, j))) tr)). exists j.
      exact (proj1 (t_emit_app (evs i) (evs2 i j) (T (i, j)) tr) Ht).
Qed.

(** [cpsI_pull] with events. *)
Lemma cpsIE_pull : forall {I J} (f : I -> J) (P : config -> Prop) (evs : J -> list event) (Q : J -> config -> Prop),
  (forall j, exists i, f i = j) -> cpsIE P evs Q -> cpsIE P (fun i => evs (f i)) (fun i => Q (f i)).
Proof.
  intros I J f P evs Q Hs H T c HP Hk.
  apply (rz_conseq' segs c (t_alt (fun j => t_emit (evs j) (fun tr => exists i, f i = j /\ T i tr)))).
  - apply (H _ c HP). intros j c' Hq. destruct (Hs j) as [i0 Hi0].
    apply (realizes_alt_fiber (fun i => f i = j) T c' i0 Hi0). intros i Hi. apply Hk. rewrite Hi. exact Hq.
  - intros tr. unfold t_alt, t_emit. split.
    + intros (j & [Hp | (tr' & -> & i & Hi & Ht)]).
      * destruct (Hs j) as [i0 <-]. exists i0. left. exact Hp.
      * exists i. right. exists tr'. rewrite Hi. split; [reflexivity| exact Ht].
    + intros (i & [Hp | (tr' & -> & Ht)]).
      * exists (f i). left. exact Hp.
      * exists (f i). right. exists tr'. split; [reflexivity|]. exists i. split; [reflexivity| exact Ht].
Qed.

(** A single-continuation [cpsE] read as an indexed one whose index nothing reads (an inhabited index type). *)
Lemma cpsIE_of_cpsE : forall {I} (i0 : I) (P Q : config -> Prop) evs,
  cpsE segs P evs Q -> cpsIE P (fun _ : I => evs) (fun _ => Q).
Proof.
  intros I i0 P Q evs H T c HP Hk.
  apply (rz_conseq' segs c (t_emit evs (fun tr => exists i, True /\ T i tr))).
  - apply (H _ c HP). intros c' Hq. exact (realizes_alt_fiber (fun _ => True) T c' i0 Logic.I (fun i _ => Hk i c' Hq)).
  - eapply t_eq_trans; [| apply (t_emit_alt i0 evs T)]. intros tr. unfold t_emit, t_alt. split.
    + intros [Hp | (tr' & -> & i & _ & Ht)]; [left; exact Hp| right; exists tr'; split; [reflexivity| exists i; exact Ht]].
    + intros [Hp | (tr' & -> & i & Ht)];
        [left; exact Hp| right; exists tr'; split; [reflexivity| exists i; split; [exact Logic.I| exact Ht]]].
Qed.


(** The events and targets restated index by index (e.g. after a computation that holds for every index). *)
Lemma cpsIE_ext : forall {I} (P : config -> Prop) (evs evs' : I -> list event) (Q Q' : I -> config -> Prop),
  cpsIE P evs Q -> (forall i, evs' i = evs i) -> (forall i c, Q i c -> Q' i c) -> cpsIE P evs' Q'.
Proof.
  intros I P evs evs' Q Q' H He HQ T c HP Hk.
  apply (rz_conseq' segs c (t_alt (fun i => t_emit (evs i) (T i)))).
  - apply (H T c HP). intros i c' Hq. exact (Hk i c' (HQ i c' Hq)).
  - apply t_alt_ext. intros i. rewrite (He i). apply t_eq_refl.
Qed.

(** A branch whose events and targets do not depend on the index (a driver path before any harness call), at the
    level of one config: a single-continuation proof of it realizes the indexed union. *)
Lemma realizes_alt_const : forall {I} (i0 : I) (EV : I -> list event) (E : list event) (Q : I -> config -> Prop)
    (Q0 : config -> Prop) (T : I -> TSet) c,
  (forall i, EV i = E) -> (forall i c', Q0 c' -> Q i c') -> (forall i c', Q i c' -> rz segs c' (T i)) ->
  (forall T0, (forall c', Q0 c' -> rz segs c' T0) -> rz segs c (t_emit E T0)) ->
  rz segs c (t_alt (fun i => t_emit (EV i) (T i))).
Proof.
  intros I i0 EV E Q Q0 T c HE HQ Hk H.
  assert (HC : cpsE segs (eq c) E Q0) by (intros T0 c0 <- Hk0; exact (H T0 Hk0)).
  exact (cpsIE_ext (eq c) (fun _ => E) EV (fun _ => Q0) Q (cpsIE_of_cpsE i0 (eq c) Q0 E HC) HE HQ T c eq_refl Hk).
Qed.

End RzCPSI.
