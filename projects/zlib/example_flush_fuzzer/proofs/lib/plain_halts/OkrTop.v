(* SPDX-License-Identifier: MIT *)
(** * OkrTop: halting with the exit set narrowed by a fact of the tree.

    [HaltsTopFO.must_exit_in_scfg_of_tree] asks that every exit node of the node type exits inside the set [S].
    Here the same proof runs over the node relations [nexitX S] and [nsafeX S]: [nsafeX S] adds to [nsafe] that an
    exit at this node exits inside [S], and [nexitX S] is [nexit] inside [S].  The node relation stays sound
    ([nodes_sound_X], from [Nodes.nodes_sound_fo]), and a tree is safe for [nsafeX S] when it is safe for [nsafe]
    and every exit it reaches exits inside [S] ([tsafe_X]).  So halting with the exit set [S] needs only the exits
    the tree reaches ([halts_core_of_trees_X]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Lib Require Import ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require Import TopLevel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition xok (S : list word) (n : node) (mo : Model) : Prop :=
  forall code mo', nexit n mo code mo' -> In code S.

Definition nsafeX (S : list word) (n : node) (mo : Model) : Prop := nsafe n mo /\ xok S n mo.

Definition nexitX (S : list word) (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  nexit n mo code mo' /\ In code S.

Lemma nodes_sound_X : forall (S : list word) segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep (nexitX S) minv (nsafeX S).
Proof.
  intros S segs. destruct (nodes_sound_fo segs) as [Hnl Hpend Hcomp Hsnd Hex Hprog]. constructor.
  - exact Hnl.
  - exact Hpend.
  - intros n ms mo evs X Hat Hh Hinv [Hs Hx] Hst.
    destruct (Hcomp n ms mo evs X Hat Hh Hinv Hs Hst) as [H | (code & mo' & E & Hn & Hevs)]; [left; exact H |].
    right. exists code, mo'. split; [exact E |].
    split; [split; [exact Hn | exact (Hx code mo' Hn)] | exact Hevs].
  - intros n ms mo rsp mo' evs Hat Hh Hinv [Hs _] Hst. exact (Hsnd n ms mo rsp mo' evs Hat Hh Hinv Hs Hst).
  - intros n ms mo code mo' Hat Hh Hinv [Hs _] [Hn _]. exact (Hex n ms mo code mo' Hat Hh Hinv Hs Hn).
  - intros n ms mo Hat Hh Hinv [Hs Hx].
    destruct (Hprog n ms mo Hat Hh Hinv Hs) as [H | (code & mo' & Hn)]; [left; exact H |].
    right. exists code, mo'. split; [exact Hn | exact (Hx code mo' Hn)].
Qed.

Lemma tsafe_X : forall (S : list word) {R : Type} (t : itree node R) mo,
  tsafe nstep nsafe t mo ->
  (forall tr0 code fs, texit nstep nexit t mo (tr0 ++ [ExitEv code fs]) -> In code S) ->
  tsafe nstep (nsafeX S) t mo.
Proof.
  intros S R t. induction t as [r | n k IH]; intros mo Hs Hx.
  - exact I.
  - cbn in Hs. destruct Hs as [Hn Hk]. cbn. split.
    + split; [exact Hn |]. intros code mo' He.
      apply (Hx [] code (m_fs mo')). cbn. left. exists code, mo'. split; [exact He | reflexivity].
    + intros rsp mo' evs Hst. apply (IH rsp mo' (Hk rsp mo' evs Hst)).
      intros tr0 code fs He. apply (Hx (evs ++ tr0) code fs). cbn. right.
      exists rsp, mo', evs, (tr0 ++ [ExitEv code fs]). split; [exact Hst |]. split; [exact He |].
      rewrite <- app_assoc. reflexivity.
Qed.

(** [HaltsTopFO.must_exit_in_scfg_of_tree], word for word, over [nexitX S] and [nsafeX S]. *)
Theorem must_exit_in_scfg_of_tree_X : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp (S : list word),
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 ->
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep (nsafeX S) t (mo0 segs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp S Hve Hsv48 Hrdr Himpl Hleaves Hsafe.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr) as Hminv.
  destruct en as [sp brk mb dr]. cbn [must_exit_in_scfg]. cbv zeta.
  assert (EC : init_config (run_segments segs inp sp mb) pc ph sp brk mb dr lim inp
               = mkCfg (init_machine_state (run_segments segs inp sp mb) pc ph sp mb dr inp)
                       (mo0 segs lim (mkEntry sp brk mb dr) inp)).
  { unfold init_config, mo0. rewrite run_segments_reserved. reflexivity. }
  rewrite EC. clear EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb dr) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  exact (impl_run_must_exit2_cfg alloc_forced_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep (nexitX S) minv (nsafeX S)
           (nodes_sound_X S (segs ++ vdso_segments (in_kernel inp) sp mb)) S t _ _ _ Himpl' Hleaves
           (mo0_not_halted _ _ _ _) Hminv Hsafe (fun _ _ _ _ H => proj2 H)).
Qed.

(** [HaltsTopFO.halts_core_of_trees] with the exit set read off the exits the tree reaches. *)
Theorem halts_core_of_trees_X : forall {R : Type} segs pc ph (t : ProcInput -> ExecEntry -> itree node R)
    (Q : R -> machine_state -> Prop) (S : list word),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
      impl segs (at_node segs) (t inp en) Q (ms0 segs pc ph en inp)
      /\ leaves_unreachable_m nstep (t inp en) (mo0 segs source_alloc_limit en inp)
      /\ tsafe nstep nsafe (t inp en) (mo0 segs source_alloc_limit en inp)
      /\ (forall tr0 code fs, texit nstep nexit (t inp en) (mo0 segs source_alloc_limit en inp)
                                (tr0 ++ [ExitEv code fs]) -> In code S)) ->
  halts_core alloc_forced_cfg source_alloc_limit S (mkImage segs pc ph).
Proof.
  intros R segs pc ph t Q S Hok en inp Hve Hvi.
  destruct (Hok en inp Hve Hvi) as (Himpl & Hleaves & Hsafe & Hx).
  exact (must_exit_in_scfg_of_tree_X segs pc ph source_alloc_limit (t inp en) Q en inp S Hve
           (valid_input_va_size _ Hvi) (valid_input_channel_reader _ Hvi) Himpl Hleaves
           (tsafe_X S (t inp en) _ Hsafe Hx)).
Qed.
