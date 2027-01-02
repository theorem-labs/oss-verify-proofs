(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/B/TopB_final.v of zlib/example_dict_fuzzer: its halting theorems with the exit set narrowed to statuses 0 and 2. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_both.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_contracts Zlib_iface Zd_h_ifaceA Zlib_closedD TopA_start.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require TopB_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts Require Import HaltsOkr TopB_cert_okr.

Theorem halts_both_lim_okr : forall S, okr_codes S -> forall R : zrepsA, zlib_okDA RTA R ->
  forall lim, (AsanInit.LIMIT <= lim)%Z -> forall en inp,
    valid_entry (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg S
      (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros S HS R ZOK.
  exact (halts_both_rc_lim_okr S HS TopB_final.RCA (TopB_final.fuzz_one_zdB R ZOK) (TopB_final.ckexit_closedD TopB_final.RCA)).
Qed.

Theorem halts_both_okr : forall S, okr_codes S -> forall R : zrepsA, zlib_okDA RTA R ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg S
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
  intros S HS R ZOK en inp Hve Hvi.
  exact (halts_both_lim_okr S HS R ZOK source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
