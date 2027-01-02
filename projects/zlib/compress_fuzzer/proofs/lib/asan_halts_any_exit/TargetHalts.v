(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/asan_halts_any_exit/ThmAsan.v, SHA-256
   d059c85d901b972b31e81414e2c0bc8971c257d5d2d6d6856aa0cd4d269c2754: the contracts RCA, the walk U2W and the halting
   theorem; the agreement theorem is left out; files that nothing here uses are no longer loaded. *)
(** * TargetHalts: the halting theorem of the ASan build, and what it stands on with no premise left

    [RCA] holds the contracts of the ASan runtime, [U2W] the walk through [uncompress2].  [halts_asan] is
    [TopA_final.halts_asan] at these two.  The agreement theorem is in [ThmAsan]; no halting theorem loads it. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs
  Zlib_iface Zc_iface Zlib_closedC Zc_closed Zc_h_uncompress2 N_calz N_needsC TopA_final.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCA : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok)) fixed_commit_ok).

Lemma U2W : u2_walk_stmt RTA.
Proof. exact (runcompress2_proofA RTA). Qed.

Theorem halts_asan : TargetSafeR.NoCkFail ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs).
Proof. intros NOCK. exact (TopA_final.halts_asan RCA U2W NOCK). Qed.
