(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: the proof of halts_of_srealizes in zlib_uncompress3_fuzzer_asan_ubsan/LibA/HaltsA.v, stated for any exit set. *)
(** * asan_ubsan_halts.HaltsBS: [HaltsA.halts_of_srealizes] for any exit set

    [zlib_uncompress3_fuzzer_asan_ubsan.LibA.HaltsA.halts_of_srealizes] reads the halting core at [AnyExit.codes] off a strict
    realization whose trace set ends in [AnyExit.codes].  Its proof never uses the exit set except through
    [ShapeHaltsA.realizes_must_exit_init], which holds for every set [S]; this file states it for any [S], with
    the plain [valid_input] premise of [halts_core] passed on to the caller.  The imports are the ones of
    HaltsA.v. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan.Lib Require Import PropExec MState Frame Exec ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan.AS Require Import ShapeAlg SpinAlg ShapeHaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem halts_of_srealizes_S : forall (S : list word) segs pc ph (T : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
     srealizes vsegs (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) source_alloc_limit inp) (T inp en)
     /\ ends_in S (T inp en)) ->
  halts_core alloc_forced_cfg source_alloc_limit S (mkImage segs pc ph).
Proof.
  intros S segs pc ph T H en inp Hve Hvi.
  pose proof (H en inp Hve Hvi) as HH. cbv zeta in HH.
  destruct HH as [Hsrz Hend].
  destruct en as [sp brk mb dr]. cbn [must_exit_in_scfg]. cbn [en_sp en_brk en_mmap_base en_draw] in Hsrz.
  set (vsegs := run_segments segs inp sp mb) in *.
  apply (realizes_must_exit_init vsegs S _ (T inp (mkEntry sp brk mb dr)) (realizes_of_srealizes vsegs _ _ Hsrz) Hend).
  change (init_config vsegs pc ph sp brk mb dr source_alloc_limit inp)
    with (init_config vsegs pc ph (en_sp (mkEntry sp brk mb dr)) (en_brk (mkEntry sp brk mb dr))
                      (en_mmap_base (mkEntry sp brk mb dr)) (en_draw (mkEntry sp brk mb dr)) source_alloc_limit inp).
  rewrite (init_config_eq vsegs pc ph source_alloc_limit (mkEntry sp brk mb dr) inp).
  apply mo0_not_halted.
Qed.
