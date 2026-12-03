(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_halts_any_exit/LibA/HaltsA.v of theorem-labs/oss-verify-proofs at ad0a85d4; restated over the api driver ASan package's ShapeAlgU2/SpinAlgU2, for any memory limit. *)
(** * HaltsAU2: the api driver ASan package's twin of checksum's              

    - [halts_of_srealizes_lim]: checksum's [halts_of_srealizes] (LibA/HaltsA.v), for ANY limit [lim]: a [srealizes]
      derivation of every run from the run's initial configuration, over the run's segment list, whose trace set
      [ends_in AnyExit.codes], gives [must_exit_in_scfg alloc_forced_cfg AnyExit.codes img lim] on every valid start.
    - [ttrace_exit_any] / [tree_traces_ends_in_any]: for the plain node trees (Lib/Nodes nstep / nexit, the trace
      family TopLevel.tree_traces; this is the ASan top's family [AsanTopT.TA]).
    - [ttrace_exit_any_A] / [ptraces_ends_in_any]: for the ASan node trees (LibA/ITreeAU2 [ptraces]), over any step
      relation each of whose steps is a Lib/Nodes step or emits nothing: NodesA.nstepA is one (its NMmap arm has
      [evs = []], every other arm is [nstep]); NodesA.nexitA is [nexit] by definition.  Stated over the relation
      because LibA/NodesA does not build on lps          yet (        ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes NodesEvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2 SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.ApiAsanHalts Require Import ShapeHaltsAU2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma wev_no_exit : forall fd l code fs, ~ In (ExitEv code fs) (map (WriteEv fd) l).
Proof. intros fd l code fs Hin. apply in_map_iff in Hin as (x & Hx & _). discriminate Hx. Qed.

(** no           step emits an exit event (the twin of NodesEvs.nstep_no_kill_evs) *)
Lemma nstep_no_exit : forall n mo eff mo' evs,
  nstep n mo eff mo' evs -> forall code fs, ~ In (ExitEv code fs) evs.
Proof.
  intros n mo eff mo' evs Hst code fs.
  destruct n; cbn [nstep] in Hst;
  solve
    [ destruct Hst as (-> & _); intros []
    | destruct Hst
    | destruct Hst as (_ & [(_ & _ & ->) | (k & _ & _ & ->)]); [intros [] | apply wev_no_exit]
    | destruct Hst as (k & _ & _ & _ & ->); apply wev_no_exit
    | destruct Hst as (e & _ & H); rewrite (check_fstat_evs _ _ _ _ _ _ _ H); intros []
    | cbn [wcreate_res] in Hst; destruct Hst as (-> & _); intros []
    | unfold unlink_res in Hst; destruct rmdir; [destruct Hst| destruct Hst as (-> & _); intros []] ].
Qed.

Lemma nexit_any_exit : forall n mo1 code mo2, nexit n mo1 code mo2 -> In code AnyExit.codes.
Proof.
  intros n mo1 code mo2 H. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. apply any_exit_covers.
Qed.

Lemma in_is_prefix_full : forall (l full : list event) x, is_prefix l full -> In x l -> In x full.
Proof.
  induction l as [|y l IH]; intros full x Hp Hin; [destruct Hin|].
  destruct full as [|e full]; cbn in Hp; [contradiction|]. destruct Hp as [-> Hp].
  destruct Hin as [-> | Hin]; [left; reflexivity | right; exact (IH full x Hp Hin)].
Qed.

(** ** Trees over any step relation that emits no exit and no kill, exits by [nexit] *)
Section AnyStep.
  Variable nstepX : node -> Model -> resp -> Model -> list event -> Prop.
  Hypothesis NOEXIT : forall n mo eff mo' evs, nstepX n mo eff mo' evs -> forall code fs, ~ In (ExitEv code fs) evs.
  Hypothesis NOKILL : forall n mo eff mo' evs, nstepX n mo eff mo' evs -> forall sig fs, ~ In (KillEv sig fs) evs.

  Lemma ttrace_exit_anyX : forall {R : Type} (t : itree node R) mo tr,
    ttrace nstepX nexit t mo tr -> forall code fs, In (ExitEv code fs) tr -> In code AnyExit.codes.
  Proof.
    intros R t. induction t as [r | n k IH]; intros mo tr Htr code fs Hin.
    - cbn in Htr. subst tr. destruct Hin.
    - cbn [ttrace] in Htr. destruct Htr as [(code' & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Htr' & ->)].
      + destruct Hin as [H | []]. injection H as -> _. exact (nexit_any_exit _ _ _ _ Hex).
      + apply in_app_or in Hin as [Hin | Hin].
        * exfalso. exact (NOEXIT _ _ _ _ _ Hst code fs Hin).
        * exact (IH rsp mo' tr' Htr' code fs Hin).
  Qed.

  Lemma ttrace_no_killX : forall {R : Type} (t : itree node R) mo tr,
    ttrace nstepX nexit t mo tr -> forall sig fs, ~ In (KillEv sig fs) tr.
  Proof.
    intros R t. induction t as [r | n k IH]; intros mo tr Htr sig fs.
    - cbn in Htr. subst tr. intros [].
    - cbn [ttrace] in Htr. destruct Htr as [(code & mo' & _ & ->) | (rsp & mo' & evs & tr' & Hst & Htr' & ->)].
      + intros [H | []]. discriminate H.
      + intros Hin. apply in_app_or in Hin as [Hin | Hin].
        * exact (NOKILL _ _ _ _ _ Hst sig fs Hin).
        * exact (IH rsp mo' tr' Htr' sig fs Hin).
  Qed.

  Theorem prefix_traces_ends_in_any : forall {R : Type} (t : itree node R) mo,
    ends_in AnyExit.codes (fun tr => exists full, ttrace nstepX nexit t mo full /\ is_prefix tr full).
  Proof.
    intros R t mo. split.
    - intros tr code fs (full & Hf & Hp).
      apply (ttrace_exit_anyX t mo full Hf code fs). apply (in_is_prefix_full _ _ _ Hp).
      apply in_or_app. right. left. reflexivity.
    - intros tr sig fs (full & Hf & Hp).
      apply (ttrace_no_killX t mo full Hf sig fs). apply (in_is_prefix_full _ _ _ Hp).
      apply in_or_app. right. left. reflexivity.
  Qed.
End AnyStep.

(** ** The plain node trees: TopLevel.tree_traces (the ASan top's trace family AsanTopT.TA is one) *)
Lemma ttrace_exit_any : forall {R : Type} (t : itree node R) mo tr,
  ttrace nstep nexit t mo tr -> forall code fs, In (ExitEv code fs) tr -> In code AnyExit.codes.
Proof. intros R. exact (ttrace_exit_anyX nstep nstep_no_exit). Qed.

Theorem tree_traces_ends_in_any : forall {R : Type} (t : itree node R) mo, ends_in AnyExit.codes (tree_traces t mo).
Proof. intros R t mo. exact (prefix_traces_ends_in_any nstep nstep_no_exit nstep_no_kill_evs t mo). Qed.

(** ** The ASan node trees: LibA/ITreeAU2 [ptraces] over a step relation of NodesA.nstepA's shape *)
Definition steps_or_silent (nstepX : node -> Model -> resp -> Model -> list event -> Prop) : Prop :=
  forall n mo eff mo' evs, nstepX n mo eff mo' evs -> nstep n mo eff mo' evs \/ evs = [].

Lemma silent_no_exit : forall nstepX, steps_or_silent nstepX ->
  forall n mo eff mo' evs, nstepX n mo eff mo' evs -> forall code fs, ~ In (ExitEv code fs) evs.
Proof.
  intros nstepX H n mo eff mo' evs Hs code fs. destruct (H _ _ _ _ _ Hs) as [Hn | ->].
  - exact (nstep_no_exit _ _ _ _ _ Hn code fs).
  - intros [].
Qed.

Lemma silent_no_kill : forall nstepX, steps_or_silent nstepX ->
  forall n mo eff mo' evs, nstepX n mo eff mo' evs -> forall sig fs, ~ In (KillEv sig fs) evs.
Proof.
  intros nstepX H n mo eff mo' evs Hs sig fs. destruct (H _ _ _ _ _ Hs) as [Hn | ->].
  - exact (nstep_no_kill_evs _ _ _ _ _ Hn sig fs).
  - intros [].
Qed.

Lemma ttrace_exit_any_A : forall nstepX, steps_or_silent nstepX ->
  forall {R : Type} (t : itree node R) mo tr,
  ttrace nstepX nexit t mo tr -> forall code fs, In (ExitEv code fs) tr -> In code AnyExit.codes.
Proof. intros nstepX H R. exact (ttrace_exit_anyX nstepX (silent_no_exit nstepX H)). Qed.

Theorem ptraces_ends_in_any : forall nstepX, steps_or_silent nstepX ->
  forall {R : Type} (t : itree node R) mo, ends_in AnyExit.codes (ITreeAU2.ptraces nstepX nexit t mo).
Proof.
  intros nstepX H R t mo.
  exact (prefix_traces_ends_in_any nstepX (silent_no_exit nstepX H) (silent_no_kill nstepX H) t mo).
Qed.

(** ** Halting from a derivation of the run, at any limit *)
Theorem halts_of_srealizes_lim : forall segs pc ph lim (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (T inp en)
     /\ ends_in AnyExit.codes (T inp en)) ->
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros segs pc ph lim T H en inp Hve Hvi.
  pose proof (H en inp Hve (valid_input_either_of_valid_input inp Hvi)) as HH. cbv zeta in HH.
  destruct HH as [Hsrz Hend].
  destruct en as [sp brk mb dr]. cbn [must_exit_in_scfg]. cbn [en_sp en_brk en_mmap_base en_draw] in Hsrz.
  set (vsegs := run_segments segs inp sp mb) in *.
  apply (realizes_must_exit_init vsegs AnyExit.codes _ (T inp (mkEntry sp brk mb dr)) (realizes_of_srealizes vsegs _ _ Hsrz) Hend).
  change (init_config vsegs pc ph sp brk mb dr lim inp)
    with (init_config vsegs pc ph (en_sp (mkEntry sp brk mb dr)) (en_brk (mkEntry sp brk mb dr))
                      (en_mmap_base (mkEntry sp brk mb dr)) (en_draw (mkEntry sp brk mb dr)) lim inp).
  rewrite (init_config_eq vsegs pc ph lim (mkEntry sp brk mb dr) inp).
  apply mo0_not_halted.
Qed.

(** the form of checksum's HaltsA.halts_of_srealizes: halts_core at the limit *)
Corollary halts_core_of_srealizes : forall segs pc ph lim (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (T inp en)
     /\ ends_in AnyExit.codes (T inp en)) ->
  halts_core alloc_forced_cfg lim AnyExit.codes (mkImage segs pc ph).
Proof. intros segs pc ph lim T H. exact (halts_of_srealizes_lim segs pc ph lim T H). Qed.
