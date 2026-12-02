(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the issued build has no failed-check exit: its contract is trivial (D_libiface) *)
Lemma ckexit_closedF : forall RC : rt_contracts RTA, ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB XENVA XENV_FPA).
Proof. intros _. exact ck_unused_i. Qed.

Section Final.
Hypothesis ISEC : munmap_node -> madvise_node -> forall p, dl_ok p -> item_sec_stmt p.
Hypothesis IMPLP : impl_P_stmt.

Theorem base_both_final :
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc Src_zlib_example_flush_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof using ISEC IMPLP.
  pose (RC := rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok (ISEC munmap_ok madvise_ok)) fixed_commit_ok)).
  exact (base_both_rc RC (TopA_members.fuzz_one_membersF RC) (ckexit_closedF RC) IMPLP).
Qed.
End Final.

Theorem halts_both_lim : forall RC : rt_contracts RTA,
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC. exact (halts_both_rc_lim RC (TopA_members.fuzz_one_membersF RC) (ckexit_closedF RC)).
Qed.

Theorem halts_both : forall RC : rt_contracts RTA,
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof.
  intros RC en inp Hve Hvi.
  exact (halts_both_lim RC source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.

Theorem base_both : impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc Src_zlib_example_flush_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof.
  intros IMPLP.
  exact (base_both_final (fun MN AN p HOK => item_sec_ok p MN AN HOK) IMPLP).
Qed.
