(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/TopLevel.v (lines 520-557: run_of_tree, here
   must_exit_of_tree_mf, as in ck/PlainModel's must_exit_of_tree, with a halting conclusion at the may-fail setting and
   its proof changed to match) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other lemmas are new; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); the Requires of MFNodes
   and MFSafe removed, as other Requires of this file already load them (the Imports of MFNodes and MFSafe kept). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/PlainMF.v, SHA-256
   303cc570840b41be5a8c2786cd67630c4e7e035a92f0987b96541ac4f6a422d9; the two programs halt, also when the system refuses
   memory, in the outline of this file; the two statements with any exit code; the statements about whole runs stand at
   the setting of the halting theorems; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/HaltsCore.v, SHA-256
   bde0bd22065c516bb79e52c2b4a94a2251e5d4f8f69c1bef2c3b331dc254ab39; with the module paths of this target. *)
(** * ck/HaltsCore: the plain and the UBSan program halt, also in a run where the system refuses memory

    The statements stand at the setting of the halting theorems ([forced_only_cfg], [source_alloc_limit]).  They have no
    premise on the memory that the program asks for, so they hold for a run in which the system refuses memory too.
    The walk statement of [ck/PlainModel] takes every answer of the kernel; the model's step is
    [MayFailSetting.MFNodes.nstep_mf], and [ck/MFModelC.prog_model_ok_mf_D] says that the program's model is safe.
    - [halts_core_of_walk]: from a walk, every run ends with exit code 0 or 2;
    - [plain_halts_core], [ubsan_halts_core]: the two programs, from the proved walks;
    - [plain_halts_any_exit_holds], [ubsan_halts_any_exit_holds]: the statements with any exit code; their Proof.v files
      cite these theorems. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More.
Import CRSimAnd7More.ProgC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import ModelGame PlainModel ExitCodes MFModelC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require MayFailSetting TopsPU PlainWalkToday UbsanWalk.
Import MayFailSetting.MFNodes.
Import ListNotations.
Open Scope Z_scope.

(** From one walk, with no premise on the memory budget. *)
Theorem halts_core_of_walk : forall segs pc ph rs, small_image segs -> tree_walk_stmt segs pc ph rs ->
  halts_core forced_only_cfg source_alloc_limit Exits.ok_or_refused (mkImage segs pc ph).
Proof.
  intros segs pc ph rs (H1 & H2 & _ & _ & H5) W. apply halts_core_of_must_exit_in. intros en inp He Hi.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  apply (proj1 (must_exit_in_scfg_may_fail _ _ _ _ _)).
  apply (must_exit_of_ctree may_fail_cfg nstep_mf segs pc ph _ (progC_tree segs rs inp en) _ en inp nodes_sound_mf He
    Hie
           (W en inp He Hie)); [| exact (prog_exits nstep_mf segs rs inp en _)].
  intros D. rewrite res_progC_tree. exact (prog_model_ok_mf_D D segs rs pc ph _ en inp H1 H2 H5 He Hie).
Qed.

Theorem plain_halts_core : halts_core forced_only_cfg source_alloc_limit Exits.ok_or_refused Images.plain.
Proof. rewrite plain_is. exact (halts_core_of_walk _ _ _ _ small_plain PlainWalkToday.plain_walk_today). Qed.
Theorem ubsan_halts_core : halts_core forced_only_cfg source_alloc_limit Exits.ok_or_refused Images.ubsan.
Proof. rewrite ubsan_is. exact (halts_core_of_walk _ _ _ _ small_ubsan UbsanWalk.ubsan_walk). Qed.

Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof.
  exact (halts_within_budget_mono _ _ _ _ TopsPU.any_of_ok_or_refused
           (fun en inp He Hi _ => plain_halts_core en inp He Hi)).
Qed.
Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof.
  exact (halts_within_budget_mono _ _ _ _ TopsPU.any_of_ok_or_refused
           (fun en inp He Hi _ => ubsan_halts_core en inp He Hi)).
Qed.
