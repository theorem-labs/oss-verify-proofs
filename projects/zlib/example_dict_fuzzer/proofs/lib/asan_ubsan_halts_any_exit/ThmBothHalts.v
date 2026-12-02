(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_both.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_contracts Zlib_iface Zd_h_ifaceA Zlib_closedD TopA_start TopB_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require ThmBoth.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.

Theorem halts_both :
  halts_allowed_T_scfg FOCore.alloc_forced_cfg AnyExit.codes
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
  intros en inp Hve Hvi.
  exact (TopB_final.halts_both_lim RDA ThmBoth.ZOKB source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
