(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YZ03.v (halts_src2, lines 12-23) and YZ00.v (cgif_rgb_fuzzer_asan_equiv, lines 112-116) at commit theorem-labs/oss-verify-proofs@c5665593c2d8, with src2segs replaced by ubs2segs, Plain.M.init_pc and Plain.M.phdrs by Ubsan.M.init_pc and Ubsan.M.phdrs, src2_realizes by UZ02.ubs2_realizes and cgif_rgb_fuzzer_asan_equiv_lim by UZZ0.cgif_rgb_fuzzer_ubsan_equiv_lim. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the entry premise's launch conjunct, and the halting proofs read the binary against the run's segment list with the vDSO pair, through RomStable.run_init and HaltsFO.fo_exits_must_exit_run). *)
(* Modified by KAI-YUE, 2026-12: made from projects/cgif/cgif_rgb_fuzzer/proofs/lib/UbsanTops.v at commit theorem-labs/oss-verify-proofs@a8cc535bbc1c: halts_ubs2, renamed halts_ubsan_may_fail, and halts_ubsan_forced_only, restated for libtasn1's UBSan build over B.TopU's realizes fact; the forced-only proof moves that fact to the run's segment list with run_init and applies HaltsFO.fo_exits_must_exit in place of fo_exits_must_exit_run; the run_init side condition is proved by reflexivity alone; module paths changed; comments and the other theorems left out. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.libtasn1.asn1_get_length_der_fuzzer.images Require Import Ubsan.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.C Require Import YK15 YN05 YN0b UH04 YP07 HaltsFO RomStable.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B Require Import HaltsSafe HaltsSpec HaltsTops TopU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
#[local] Existing Instance YK11.fx0.

Theorem halts_ubsan_may_fail :
  halts_allowed_T_scfg may_fail_cfg AnyExit.codes
    (mkImage Ubsan.M.loaded_segments Ubsan.M.init_pc Ubsan.M.phdrs).
Proof.
  intros [sp brk mb rnd] inp Hen Hinp.
  pose proof (valid_input_va_size _ Hinp) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb [Hfit Hlau]]]].
  unfold must_exit_in_scfg. cbv zeta.
  apply (halts_of_realizes (run_segments ubs2segs inp sp mb) byte_codes _ _ sp brk mb rnd source_alloc_limit inp (SPEC inp)).
  - apply run_init; [reflexivity |].
    apply tasn1_ubsan_realizes; try assumption. apply SRC_LIM_MIN_le_source.
  - apply SPEC_tsafe.
Qed.

Theorem halts_ubsan_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source codes02
    (mkImage Ubsan.M.loaded_segments Ubsan.M.init_pc Ubsan.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_scfg.
  intros [sp brk mb rnd] inp Hen Hinp.
  pose proof (valid_input_va_size _ Hinp) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb [Hfit Hlau]]]].
  unfold must_exit_in_scfg. cbv zeta.
  apply (fo_exits_must_exit (run_segments ubs2segs inp sp mb) codes02 _ (SPEC inp)).
  - apply fo_of_realizes. apply run_init; [reflexivity |].
    apply tasn1_ubsan_realizes; try assumption. apply SRC_LIM_MIN_le_source.
  - apply SPEC_shape_ok02.
  - reflexivity.
Qed.
