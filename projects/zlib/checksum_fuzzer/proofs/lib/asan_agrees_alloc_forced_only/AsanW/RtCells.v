(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. Addresses of this
   build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma no_image_asan : forall s1 s2, 0x5f7000 <= s1 -> no_image asegs s1 s2.
Proof using . ltac2:(PinC.pin_clear []). intros s1 s2 H z Hz. apply ref_find_segment_none; lia. Qed.

End CANSEC1.
Notation rt_got m :=
  (rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                Symbols.Asan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_got_ric m := (rw_cells asegs m 0x9a2f0 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan21replace_intrin_cachedE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rt_inited m := (rw_cells asegs m Symbols.Asan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8
  1)]).
Notation rt_layout m := (rw_cells asegs m Symbols.Asan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8
  (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Notation rt_real_mem m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64
  Symbols.Asan.s_memcpy); C8 (Z_to_bv 64 Symbols.Asan.s_memset)]).
Notation rt_real_wcslen m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64
  Symbols.Asan.s_memchr)]).
Notation rt_real_read m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64
  Symbols.Asan.s_read)]).
Notation rt_real_printf m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
  Symbols.Asan.s_vprintf); C8 (Z_to_bv 64 Symbols.Asan.s_vfprintf)]).
