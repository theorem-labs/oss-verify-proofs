(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: sx32_lit, zx32_lit, sx16_lit, zx16_lit, zxb_lit, sxb_lit, zx32_small, lits, lstep,
   if_lit, nth_error_upd_other, nth_error_upd_here, skipn_upd_here, skipn_S_nth, callp, Box, boxed, box, unbox,
   amo_alignedD_intro, amo_alignedW_intro, amo_align, amo_stepA, word_range moved to
   lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the walks for any image), into its
   module AKit, which this file Exports; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 5 section
   lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v, SHA-256
   43715496a2314b6e458cdc8a6b7709c04e33d7295f6de51ed6854a1736ac8631; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v, SHA-256
   f0883fee7ca4e9c99d37da778e24d8b5c1f8fb78c6e98a3ad942173407c5675c; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Export KitCore.AKit.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.


End CANSEC1.


Section CANSEC2. Context {rc : runConstT}.
Lemma land_ones_l : forall y, 0 <= y < 2^64 -> Z.land 18446744073709551615 y = y.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_ones_r : forall y, 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite Z.land_comm. apply land_ones_l. assumption. Qed.

Lemma bytes_at_read8 : forall m a (v : word),
  bytes_at asegs m a (le8 v) -> ov_read_bytes asegs m (wa a) 8 = Some (le8 v).
Proof using . ltac2:(PinC.pin_clear []).
  intros m a v H.
  assert (L : length (le8 v) = 8%nat) by apply length_le8.
  pose proof (bytes_at_ov_read asegs m a (le8 v) 0 8 H ltac:(rewrite L; lia)) as R.
  rewrite Z.add_0_r in R. rewrite R. f_equal.
Qed.

Lemma bytes_at_agree : forall m m' a bs,
  bytes_at asegs m a bs -> (forall i, a <= i < a + Z.of_nat (length bs) -> m' (wa i) = m (wa i)) ->
  bytes_at asegs m' a bs.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' a bs (H0 & H1 & HB) HM. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite HM by lia. reflexivity.
Qed.


End CANSEC2.

Section CANSEC3. Context {rc : runConstT}.
End CANSEC3.

Section CANSEC4. Context {rc : runConstT}.

End CANSEC4.


