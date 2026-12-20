(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: theorem halts_of_srealizes of projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/LibA/HaltsA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, as halts_of_srealizes_C: the exit set is a parameter C in place of AnyExit.codes, and the premise asks for valid_input in place of valid_input_either. *)
(** * asan_ubsan_halts.HaltsC: [LibA.HaltsA.halts_of_srealizes] of [asan_ubsan_halts_any_exit] for any exit set

    The theorem [halts_of_srealizes] of [asan_ubsan_halts_any_exit/LibA/HaltsA.v] with the exit set a parameter [C] in place
    of [AnyExit.codes]: the same proof text, which never used what the set holds.  Its premise is asked for a
    [valid_input] (the inputs [halts_core] quantifies over) rather than for every [valid_input_either]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame Exec ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg ShapeHaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem halts_of_srealizes_C : forall segs pc ph (C : list word) (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) source_alloc_limit inp) (T inp en)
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
