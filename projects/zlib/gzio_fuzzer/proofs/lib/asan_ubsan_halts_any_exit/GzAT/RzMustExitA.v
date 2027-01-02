(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import RzCPS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Section RzMustExit.
Variable segs : list Segment.
Variable S : list word.

Definition no_kill (T : TSet) : Prop := forall tr sig f, T tr -> ~ In (KillEv sig f) tr.
Definition exits_in (T : TSet) : Prop := forall tr code f, T tr -> In (ExitEv code f) tr -> In code S.

Lemma no_kill_eq : forall T T', t_eq T T' -> no_kill T -> no_kill T'.
Proof. intros T T' Heq H tr sig f HT. apply (H tr sig f). apply (proj2 (Heq tr)). exact HT. Qed.

Lemma exits_in_eq : forall T T', t_eq T T' -> exits_in T -> exits_in T'.
Proof. intros T T' Heq H tr code f HT. apply (H tr code f). apply (proj2 (Heq tr)). exact HT. Qed.

Lemma branch_events : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  (forall j, T j []) -> t_alt (fun j => t_emit (evs j) (T j)) (evs i).
Proof. intros I evs T i H. exists i. right. exists []. split; [symmetry; apply app_nil_r | apply H]. Qed.

Lemma no_kill_branch : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  no_kill (t_alt (fun j => t_emit (evs j) (T j))) -> no_kill (T i).
Proof.
  intros I evs T i H tr sig f HT Hin. apply (H (evs i ++ tr) sig f).
  - exists i. right. exists tr. split; [reflexivity | exact HT].
  - apply in_or_app. right. exact Hin.
Qed.

Lemma exits_in_branch : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  exits_in (t_alt (fun j => t_emit (evs j) (T j))) -> exits_in (T i).
Proof.
  intros I evs T i H tr code f HT Hin. apply (H (evs i ++ tr) code f).
  - exists i. right. exists tr. split; [reflexivity | exact HT].
  - apply in_or_app. right. exact Hin.
Qed.

Definition leaf_ok (c : config) : Prop :=
  forall code, m_halted (cfg_model c) = Some code -> In code S /\ m_killed (cfg_model c) = None.

Lemma leaf_ok_unhalted : forall c, m_halted (cfg_model c) = None -> leaf_ok c.
Proof. intros c H code Hc. congruence. Qed.

Lemma sstep_leaf_ok : forall c evs c' (T : TSet),
  sstep segs c evs (SNext c') -> T evs -> no_kill T -> exits_in T -> leaf_ok c'.
Proof.
  intros c evs c' T Hss HT Hnk Hex code Hh.
  destruct (sstep_next_halts_by_exit segs c evs c' Hss)
    as [Hn | [(evs0 & code' & He & Hh' & Hk') | (evs0 & sig & He & Hk')]].
  - congruence.
  - rewrite Hh in Hh'. injection Hh' as <-. split; [| exact Hk'].
    apply (Hex evs code (m_fs (cfg_model c')) HT). rewrite He. apply in_or_app. right. left. reflexivity.
  - exfalso. apply (Hnk evs sig (m_fs (cfg_model c')) HT). rewrite He. apply in_or_app. right. left. reflexivity.
Qed.

Theorem realizes_must_exit_in_at_cfg : forall c T,
  realizes segs c T -> no_kill T -> exits_in T -> leaf_ok c -> must_exit_in_at_cfg rz_cfg segs S c.
Proof.
  intros c T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros Hnk Hex Hleaf.
  - destruct Hnode as [Hstep Hinv].
    apply must_exit_in_at_cfg_running.
    + exact (sstep_cfg_not_halted segs rz_cfg c (evs i0) (SNext (nx i0)) (Hstep i0)).
    + exists (evs i0), (SNext (nx i0)). exact (Hstep i0).
    + intros e Herr. destruct (Hinv e SError Herr) as (i & _ & E). discriminate E.
    + intros e c' Hss. destruct (Hinv e (SNext c') Hss) as (i & -> & E). injection E as ->.
      apply (IH i (no_kill_branch I evs T i Hnk) (exits_in_branch I evs T i Hex)).
      apply (sstep_leaf_ok c (evs i) (nx i) (t_alt (fun j => t_emit (evs j) (T j)))).
      * exact (sstep_cfg_sub segs rz_cfg _ _ _ (Hstep i)).
      * apply branch_events. intros j. exact (realizes_nonempty segs _ _ (Hcont j)).
      * exact Hnk.
      * exact Hex.
  - destruct (m_halted (cfg_model c)) as [code|] eqn:Ec; [|congruence].
    destruct (Hleaf code Ec) as [Hin Hk].
    exact (must_exit_in_at_cfg_halted rz_cfg segs S c code Ec Hin Hk).
  - apply IH; [| | exact Hleaf].
    + exact (no_kill_eq T' T (t_eq_sym T T' Heq) Hnk).
    + exact (exits_in_eq T' T (t_eq_sym T T' Heq) Hex).
Qed.

(** The source's unfiltered form is not given by a filtered realization; the name now reads the
    filtered run, like [realizes_must_exit_in_at_cfg]. *)

End RzMustExit.

Corollary realizes_must_exit_in : forall segs S pc ph sp brk0 mbase rnd lim inp T,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) T ->
  no_kill T -> exits_in S T ->
  must_exit_in_scfg rz_cfg S (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros segs S pc ph sp brk0 mbase rnd lim inp T H Hnk Hex.
  apply (realizes_must_exit_in_at_cfg (run_segments segs inp sp mbase) S _ T H Hnk Hex).
  apply leaf_ok_unhalted. reflexivity.
Qed.

(* the PER-TAIL form. A realization over Lib/RzCPS's
   [rz] (at every [tail_ok] tail, a [realizes] over [segs ++ tail] from [run_cfg segs tail c]) gives the filtered
   must-exit at each such tail. [realizes_must_exit_in_at_cfg] keeps its statement over the inductive
   [ShapeAlg.realizes] (its proof is an induction on it); this corollary applies it at the tail's segment list. *)
Corollary rz_must_exit_in_at_cfg : forall segs S c T tail,
  rz segs c T -> tail_ok tail -> no_kill T -> exits_in S T -> leaf_ok S (run_cfg segs tail c) ->
  must_exit_in_at_cfg rz_cfg (segs ++ tail) S (run_cfg segs tail c).
Proof.
  intros segs S c T tail H Htl Hnk Hex Hleaf.
  exact (realizes_must_exit_in_at_cfg (segs ++ tail) S (run_cfg segs tail c) T (H tail Htl) Hnk Hex Hleaf).
Qed.
