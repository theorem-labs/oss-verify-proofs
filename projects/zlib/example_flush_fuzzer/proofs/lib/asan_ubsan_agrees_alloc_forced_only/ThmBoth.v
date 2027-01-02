(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/BothMain.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_both.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs
  TopB_cert.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require TopB_final.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Rnd Zlib_iface Zc_iface Zlib_closed Zf_h_sync Zh_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCB : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok)) fixed_commit_ok).

Definition IMPLP : impl_P_stmt :=
  P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all
    (fun CE RN => P.Zh_closed.zf_rinv_zRF).

Theorem base_both_budgets :
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc Src_zlib_example_flush_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof. exact (TopB_final.base_both IMPLP). Qed.

Theorem halts_both :
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof. exact (TopB_final.halts_both RCB). Qed.
