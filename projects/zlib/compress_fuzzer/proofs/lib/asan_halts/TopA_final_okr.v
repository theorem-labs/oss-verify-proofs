(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/TopA_final.v of this fuzz target: the ASan halting theorems with the exit set narrowed to statuses 0 and 2. *)
(* Modified by Theorem Labs, 2027-01: files that nothing here uses are no longer loaded. *)
(** * TopA_final_okr: [TopA_final.halts_asan_lim] and [TopA_final.halts_asan] with the exit set narrowed to
    [Exits.ok_or_refused]: the same closed contracts, through [TopA_cert_okr.halts_asan_rc_lim_okr]. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs
  Zlib_iface Zc_iface Zlib_closedC Zc_closed N_calz N_needsC TopA_cert.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import TopA_start.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import TopA_final.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts Require Import TopA_cert_okr.

Theorem halts_asan_lim_okr : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) lim en inp.
Proof. intros RC U2W NOCK. exact (halts_asan_rc_lim_okr NOCK RC (fuzz_one_closedC RC U2W NOCK) (ckexit_closedC RC)). Qed.

Theorem halts_asan_okr : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs).
Proof.
  intros RC U2W NOCK en inp Hve Hvi.
  exact (halts_asan_lim_okr RC U2W NOCK source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
