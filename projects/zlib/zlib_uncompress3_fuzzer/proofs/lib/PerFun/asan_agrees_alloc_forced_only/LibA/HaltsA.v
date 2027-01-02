(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/HaltsA.v, SHA-256
   4fe75fe356af1502e97748a7b0df89ce0221ac02a6553c7ece4172aff0d8e1b6; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/HaltsA.v, SHA-256
   4597c0f7213bd38d2981a5ff761809cabd2ab8126186b49daf185c623730b048; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  MemAnd3More ITree Nodes.
Import RegsEquivAnd2More.Frame MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.
Import AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  ShapeHaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma in_map_WriteEv_no_exit : forall fd l code fs, ~ In (ExitEv code fs) (map (WriteEv fd) l).
Proof. intros fd l code fs Hin. apply in_map_iff in Hin as (x & Hx & _). discriminate Hx. Qed.

Lemma nstep_no_exit : forall n mo eff mo' evs,
  nstep n mo eff mo' evs -> forall code fs, ~ In (ExitEv code fs) evs.
Proof.
  intros n mo eff mo' evs Hst code fs.
  destruct n; cbn [nstep] in Hst.
  - destruct Hst as (k & _ & _ & _ & ->). apply in_map_WriteEv_no_exit.
  - destruct Hst as (_ & Hst).
    destruct (Z.of_nat (length (concat bufs)) =? 0).
    + destruct Hst as (_ & ->). intros [].
    + destruct Hst as (k & _ & _ & ->). apply in_map_WriteEv_no_exit.
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
  - destruct Hst as (-> & _); intros [].
Qed.

Lemma nexit_any_exit : forall n mo1 code mo2, nexit n mo1 code mo2 -> In code AnyExit.codes.
Proof.
  intros n mo1 code mo2 H. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. apply any_exit_covers.
Qed.

Lemma ttrace_exit_any : forall {R : Type} (t : itree node R) mo tr,
  ttrace nstep nexit t mo tr -> forall code fs, In (ExitEv code fs) tr -> In code AnyExit.codes.
Proof.
  intros R t. induction t as [r | n k IH]; intros mo tr Htr code fs Hin.
  - cbn in Htr. subst tr. destruct Hin.
  - cbn [ttrace] in Htr. destruct Htr as [(code' & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Htr' & ->)].
    + destruct Hin as [H | []]. injection H as -> _. exact (nexit_any_exit _ _ _ _ Hex).
    + apply in_app_or in Hin as [Hin | Hin].
      * exfalso. exact (nstep_no_exit _ _ _ _ _ Hst code fs Hin).
      * exact (IH rsp mo' tr' Htr' code fs Hin).
Qed.

Lemma in_is_prefix_full : forall (l full : list event) x, is_prefix l full -> In x l -> In x full.
Proof.
  induction l as [|y l IH]; intros full x Hp Hin; [destruct Hin|].
  destruct full as [|e full]; cbn in Hp; [contradiction|]. destruct Hp as [-> Hp].
  destruct Hin as [-> | Hin]; [left; reflexivity | right; exact (IH full x Hp Hin)].
Qed.

Theorem tree_traces_ends_in_any : forall {R : Type} (t : itree node R) mo, ends_in AnyExit.codes (tree_traces t mo).
Proof.
  intros R t mo. split.
  - intros tr code fs (full & Hf & Hp).
    apply (ttrace_exit_any t mo full Hf code fs). apply (in_is_prefix_full _ _ _ Hp). apply in_or_app. right. left. reflexivity.
  - intros tr sig fs H. apply (tree_traces_no_kill t mo _ H sig fs). apply in_or_app. right. left. reflexivity.
Qed.

Theorem halts_of_srealizes : forall segs pc ph (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
     (* the run reads the run's list run_segments = segs ++ the vDSO pair, and starts at that
        list's init_config (the form of TopLevelGen's side_ok_of_srealizes) *)
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) source_alloc_limit inp) (T inp en)
     /\ ends_in AnyExit.codes (T inp en)) ->
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes (mkImage segs pc ph).
Proof.
  intros segs pc ph T H en inp Hve Hvi.
  pose proof (H en inp Hve (valid_input_either_of_valid_input inp Hvi)) as HH. cbv zeta in HH.
  destruct HH as [Hsrz Hend].
  destruct en as [sp brk mb dr]. cbn [must_exit_in_scfg]. cbn [en_sp en_brk en_mmap_base en_draw] in Hsrz.
  set (vsegs := run_segments segs inp sp mb) in *.
  apply (realizes_must_exit_init vsegs AnyExit.codes _ (T inp (mkEntry sp brk mb dr)) (realizes_of_srealizes vsegs _ _ Hsrz) Hend).
  change (init_config vsegs pc ph sp brk mb dr source_alloc_limit inp)
    with (init_config vsegs pc ph (en_sp (mkEntry sp brk mb dr)) (en_brk (mkEntry sp brk mb dr))
                      (en_mmap_base (mkEntry sp brk mb dr)) (en_draw (mkEntry sp brk mb dr)) source_alloc_limit inp).
  rewrite (init_config_eq vsegs pc ph source_alloc_limit (mkEntry sp brk mb dr) inp).
  apply mo0_not_halted.
Qed.
