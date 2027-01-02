(* SPDX-License-Identifier: MIT *)
(** * Halts.HaltsTree: a build halts if its run is described by a node tree

    The agreement proofs of the api driver describe each build's run by a node tree [t] (Lib/ITree): the machine
    reaches every syscall node of [t] in finitely many instruction steps ([impl]), no [Ret] leaf of [t] is reachable
    ([leaves_unreachable_m]), and every node's side condition holds ([tsafe]).  [itree] is an inductive type, so every
    path through [t] is finite; with no reachable leaf, every path ends at an [NExit] node.  That is a halting proof:
    [ITreeFO.impl_run_must_exit2_cfg] turns it into [MustExit.must_exit_in_at_cfg] at the memory-only forced
    configuration, and [MustExit.must_exit_in_scfg_mono] moves it down to [Run.forced_only_cfg], the configuration of
    the release's halting statements ([Shapes.halts_within_budget]).

    So the halting statements need no driver lemma beyond the trees the agreement statements already need, at a
    budget the tree's model-level proof covers.  [halts_of_trees] states this once for any image and tree; the
    budget premise of the halting statement is not used. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState Exec ITree Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** Every exit node exits with a status in [AnyExit.codes]: the status is masked to its low byte. *)
Lemma nexit_any : forall n mo1 code mo2, nexit n mo1 code mo2 -> In code AnyExit.codes.
Proof.
  intros n mo1 code mo2 H. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. apply any_exit_covers.
Qed.

(** One run, from its tree. *)
Lemma must_exit_of_tree : forall {R : Type} segs pc ph lim (t : itree node R) (Q : R -> machine_state -> Prop) en inp,
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 -> in_channel_reader inp = true -> valid_image inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hve Hsv48 Hrdr Hvim Himpl Hleaves Hsafe.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr Hvim) as Hminv.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg _ _ _ _ _
           (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) t Q
                (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_mmap_base en_draw en_brk] in *.
  set (V := vdso_segments (in_kernel inp) sp mb) in *.
  cbn [must_exit_in_scfg].
  assert (Hc : init_config (run_segments segs inp sp mb) pc ph sp brk mb rnd lim inp
               = mkCfg (init_machine_state (segs ++ V) pc ph sp mb rnd inp) (mo0 segs lim (mkEntry sp brk mb rnd) inp)).
  { unfold mo0. cbn [en_sp en_mmap_base en_draw en_brk].
    rewrite <- (run_segments_reserved segs inp sp mb). reflexivity. }
  assert (Hv : run_segments segs inp sp mb = segs ++ V) by reflexivity.
  rewrite Hc, Hv.
  apply must_exit_in_at_cfg_init_ms.
  exact (impl_run_must_exit2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep nexit minv nsafe
           (nodes_sound_fo (segs ++ V)) AnyExit.codes t _ _ _ Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe
           nexit_any).
Qed.

(** The release's halting shape at budget [lim], from a tree for every valid launch: [IMPL] is the machine half
    (the walk of the binary against the tree), [MOK] the model half (no leaf, every side condition), the same two
    obligations [TopLevel.tree_ok] collects for an agreement statement. *)
Section HaltsOfTrees.
  Variables (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z).
  Variables (R : Type) (t : prog_tree R) (Q : R -> machine_state -> Prop).

  Hypothesis IMPL : forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    impl segs (at_node segs) (t inp en) Q (ms0 segs pc ph en inp).
  Hypothesis MOK : forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    leaves_unreachable_m nstep (t inp en) (mo0 segs lim en inp) /\ tsafe nstep nsafe (t inp en) (mo0 segs lim en inp).

  Theorem halts_of_trees : halts_allowed_T_scfg_budgets forced_only_cfg lim AnyExit.codes (mkImage segs pc ph).
  Proof.
    intros en inp Hve Hvi _.
    assert (Hvie : valid_input_either inp) by exact (valid_input_either_of_valid_input _ Hvi).
    destruct (MOK en inp Hve Hvie) as [Hl Hs].
    exact (must_exit_of_tree segs pc ph lim (t inp en) Q en inp Hve (valid_input_either_va_size _ Hvie)
             (valid_input_either_reader _ Hvie) (valid_input_either_image _ Hvie) (IMPL en inp Hve Hvie) Hl Hs).
  Qed.
End HaltsOfTrees.
