(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_agrees_alloc_forced_only/B/TopB_final.v, its two halting theorems with the exit set narrowed to exit 0 or 2. *)
(** * TopB_final_okr: B/TopB_final's two halting theorems with the exit set narrowed to [Exits.ok_or_refused]

    The same terms as [B/TopB_final.halts_both_lim] and [B/TopB_final.halts_both], over
    [TopB_cert_okr.halts_both_rc_lim_okr] in place of [B/TopB_cert.halts_both_rc_lim]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_both.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst ZApiF ZHarnessF ZInstF ZHarnessFok ZApiOkF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs Zlib_iface Zf_iface Zf_needs Zf_closed TopB_cert.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import TopA_start.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require TopA_members.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require TopB_final.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_halts Require Import TopB_cert_okr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_both_lim_okr : forall RC : rt_contracts RTA,
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC. exact (halts_both_rc_lim_okr RC (TopA_members.fuzz_one_membersF RC) (TopB_final.ckexit_closedF RC)).
Qed.

Theorem halts_both_okr : forall RC : rt_contracts RTA,
  halts_allowed_T_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof.
  intros RC en inp Hve Hvi.
  exact (halts_both_lim_okr RC source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
