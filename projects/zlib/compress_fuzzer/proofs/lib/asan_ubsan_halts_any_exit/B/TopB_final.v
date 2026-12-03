(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the hand-off checks are evaluated on the hand-off states the start-up certificate computes for each CONFIG_RSEQ value instead of the recorded ones. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/TopB_cert.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 43 of its 56 lines of code are new or changed and 36 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs
  Zlib_iface Zc_iface Zlib_closedC Zc_closed N_calz N_needsC TopB_cert.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import TopA_start.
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

Section Final.
Hypothesis ISEC : munmap_node -> madvise_node -> forall p, dl_ok p -> item_sec_stmt p.

Hypothesis U2W : u2_walk_stmt RTA.
Hypothesis NOCK : TargetSafeR.NoCkFail.
Hypothesis IMPLP : impl_P_stmt.

Theorem base_both_final :
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof using ISEC U2W NOCK IMPLP.
  pose (RC := rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok (ISEC munmap_ok madvise_ok)) fixed_commit_ok)).
  exact (base_both_rc RC (fuzz_one_closedC RC U2W NOCK) (ckexit_closedC RC) NOCK IMPLP).
Qed.
End Final.

Theorem base_both : u2_walk_stmt RTA -> TargetSafeR.NoCkFail -> impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof. intros U2W NOCK IMPLP. exact (base_both_final (fun MN AN p HOK => item_sec_ok p MN AN HOK) U2W NOCK IMPLP). Qed.

Theorem halts_both_lim : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) lim en inp.
Proof. intros RC U2W NOCK. exact (halts_both_rc_lim RC (fuzz_one_closedC RC U2W NOCK) (ckexit_closedC RC)). Qed.

Theorem halts_both : forall RC : rt_contracts RTA, u2_walk_stmt RTA -> TargetSafeR.NoCkFail ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof.
  intros RC U2W NOCK en inp Hve Hvi.
  exact (halts_both_lim RC U2W NOCK source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
