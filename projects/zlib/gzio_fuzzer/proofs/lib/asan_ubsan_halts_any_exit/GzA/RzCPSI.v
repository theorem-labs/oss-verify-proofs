(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import RzCPS.
Import ListNotations.

(* ------------------------------------------------------------------------- *)
(* Trace-set facts                                                           *)
(* ------------------------------------------------------------------------- *)





(** Re-indexing along a surjection: the union over [I] of [T (f i)] is the union over [J] of [T]. *)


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




(** The same events before an indexed stretch (an inhabited index type). *)

(** Two indexed stretches in sequence, the second's events after the first's (an inhabited second index). *)

(** [cpsI_pull] with events. *)

(** A single-continuation [cpsE] read as an indexed one whose index nothing reads (an inhabited index type). *)


(** The events and targets restated index by index (e.g. after a computation that holds for every index). *)

(** A branch whose events and targets do not depend on the index (a driver path before any harness call), at the
    level of one config: a single-continuation proof of it realizes the indexed union. *)

End RzCPSI.
