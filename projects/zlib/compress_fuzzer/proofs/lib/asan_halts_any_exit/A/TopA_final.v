(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: the agreement theorem from the plain program's refinement is taken out; files
   that nothing here uses are no longer loaded. *)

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

Lemma fuzz_one_closedC : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A.
Proof.
  intros RC U2W NOCK.
  exact (fuzz_one_of_walksC RTA RC rta_art_xfacts OUT_repA ERR_repA IO_FPA ERR_locA OUT_locA IO_imgA
           (zc_needsA RC rta_io (rta_calloc_sec grant_node_ok fixed_commit_pab_ok)) U2W NOCK).
Qed.

(* the issued build has no failed-check exit: its contract is trivial (D_libiface), and NoCkFail rules the
   failed check out in the harness walk (Zc_h_fuzz) *)
Lemma ckexit_closedC : forall RC : rt_contracts RTA, ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB XENVA XENV_FPA).
Proof. intros _. exact ck_unused_i. Qed.

(** The halting reading: [TopA_cert.halts_asan_rc_lim] at the closed
    driver facts [fuzz_one_closedC] / [ckexit_closedC], read at the run's own budget. *)
Theorem halts_asan_lim : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) lim en inp.
Proof. intros RC U2W NOCK. exact (halts_asan_rc_lim RC (fuzz_one_closedC RC U2W NOCK) (ckexit_closedC RC)). Qed.

Theorem halts_asan : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs).
Proof.
  intros RC U2W NOCK en inp Hve Hvi.
  exact (halts_asan_lim RC U2W NOCK source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
