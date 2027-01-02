(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: theorem halts_of_srealizes of projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts_any_exit/LibA/HaltsA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, as halts_of_srealizes_C: the exit set is a parameter C in place of AnyExit.codes, and the premise asks for valid_input in place of valid_input_either. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts/HaltsC.v,
   SHA-256 b3d3031b8ed1b7bbc101a81def17d4939e81e494f789344116c213c3ca9eaa6f; the exits of the model's traces (new), and
   halting from a walk for any exit set, once for both ASan builds; names of files that are joined now; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/AsanHalts.v, SHA-256
   cf95446a69ee047f9d2c925d139e0210eb028ce2c559c715d23c5d34ae885428; with the module paths of this target. *)
(** * ck/AsanHalts: exits of the model's traces, and halting from a walk with any exit set

    For both ASan builds; no image and no build stands in this file.
    - [prog_ends_okr]: every trace of the program's model that ends in an exit has status 0 or 2, and none ends in a
      kill, whatever the choices, the image and the entry are ([ExitCodes.prog_exits]);
    - [halts_of_srealizes_C]: an image whose run realizes a trace family halts with the exit codes of that family. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  MemAnd3More ITree Nodes CTree CTreeGame.
Import RegsEquivAnd2More.Frame MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More.
Import CRSimAnd7More.ProgC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.
Import AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  ShapeHaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require HaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require CTreeRun ExitCodes.
Import ListNotations.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Open Scope Z_scope.

(** A trace of a choice tree has only exits that its exit nodes allow. *)
Lemma angel_exit : forall {R} S (PR : R -> Model -> Prop) (c : ctree node R) mo tr,
  call nstep (CTreeRun.exits_ok node nexit S) PR c mo -> angel nstep nexit c mo tr Kend ->
  forall code fs, In (ExitEv code fs) tr -> In code S.
Proof.
  intros R S PR c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr HC HA code fs Hin; cbn in HC, HA.
  - rewrite HA in Hin. destruct Hin.
  - destruct HC as [HN HK]. destruct HA as [(code' & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & H & ->)].
    + destruct Hin as [E | []]. injection E as -> _. exact (HN _ _ Hex).
    + apply in_app_or in Hin as [Hin | Hin]; [destruct (HaltsA.nstep_no_exit _ _ _ _ _ Hst code fs Hin) |].
      exact (IH rsp mo' tr' (HK _ _ _ Hst) H code fs Hin).
  - destruct HA as [H | H]; [exact (IHa mo tr (proj1 HC) H code fs Hin) | exact (IHb mo tr (proj2 HC) H code fs Hin)].
Qed.

Theorem prog_ends_okr : forall D segs rs inp en mo,
  ends_in OSSVerify.Core.Shapes.Exits.ok_or_refused (tree_traces (progD D segs rs inp en) mo).
Proof.
  intros D segs rs inp en mo. split.
  - intros tr code fs (full & Hf & Hp). apply tends_ttrace in Hf. rewrite <- res_progC_tree in Hf.
    apply (angel_exit _ _ _ mo full (ExitCodes.prog_exits nstep segs rs inp en mo) (res_angel _ _ _ _ _ _ _ _ Hf) code
      fs).
    apply (HaltsA.in_is_prefix_full _ _ _ Hp). apply in_or_app. right. left. reflexivity.
  - intros tr sig fs H. apply (tree_traces_no_kill _ mo _ H sig fs). apply in_or_app. right. left. reflexivity.
Qed.

Theorem halts_of_srealizes_C : forall segs pc ph (C : list word) (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) source_alloc_limit
       inp) (T inp en)
     /\ ends_in C (T inp en)) ->
  halts_core alloc_forced_cfg source_alloc_limit C (mkImage segs pc ph).
Proof.
  intros segs pc ph C T H en inp Hve Hvi.
  pose proof (H en inp Hve Hvi) as HH. cbv zeta in HH.
  destruct HH as [Hsrz Hend].
  destruct en as [sp brk mb dr]. cbn [must_exit_in_scfg]. cbn [en_sp en_brk en_mmap_base en_draw] in Hsrz.
  set (vsegs := run_segments segs inp sp mb) in *.
  apply (realizes_must_exit_init vsegs C _ (T inp (mkEntry sp brk mb dr)) (realizes_of_srealizes vsegs _ _ Hsrz) Hend).
  change (init_config vsegs pc ph sp brk mb dr source_alloc_limit inp)
    with (init_config vsegs pc ph (en_sp (mkEntry sp brk mb dr)) (en_brk (mkEntry sp brk mb dr))
                      (en_mmap_base (mkEntry sp brk mb dr)) (en_draw (mkEntry sp brk mb dr)) source_alloc_limit inp).
  rewrite (init_config_eq vsegs pc ph source_alloc_limit (mkEntry sp brk mb dr) inp).
  apply mo0_not_halted.
Qed.
