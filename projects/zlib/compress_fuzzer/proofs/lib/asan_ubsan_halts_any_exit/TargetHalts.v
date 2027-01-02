(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the hand-off checks are evaluated on the hand-off states the start-up certificate computes for each CONFIG_RSEQ value instead of the recorded ones. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/TopB_cert.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 22 of its 30 lines of code are new or changed and 41 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/ThmBoth.v, SHA-256
   06be7e075e610ede3291281812ed36b39f5cfda5916686021aae0ab814a73cd3: the contracts RCB, the walk U2W and the halting
   theorem; the agreement theorem is left out. *)
(** * TargetHalts: the halting theorem of the ASan with UBSan build, and what it stands on with no premise left

    [RCB] holds the contracts of the ASan runtime, [U2W] the walk through [uncompress2].  [halts_both] is
    [TopB_final.halts_both] at these two.  The agreement theorem is in [ThmBoth]; no halting theorem loads it. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts D_defs D_libiface L_libA D_trdefs X_xdefs
  Zlib_iface Zc_iface Zlib_closedC Zc_closed Zc_h_uncompress2 N_calz N_needsC TopB_final.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCB : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok)) fixed_commit_ok).

Lemma U2W : u2_walk_stmt RTA.
Proof. exact (runcompress2_proofA RTA). Qed.

Theorem halts_both : TargetSafeR.NoCkFail ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof. intros NOCK. exact (TopB_final.halts_both RCB U2W NOCK). Qed.
