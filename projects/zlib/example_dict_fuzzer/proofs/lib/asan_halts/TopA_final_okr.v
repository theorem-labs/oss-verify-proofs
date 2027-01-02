(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_agrees_alloc_forced_only/A/TopA_final.v of zlib/example_dict_fuzzer: its halting theorem with the exit set narrowed to statuses 0 and 2. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_state RT_rep RT_contracts D_libiface Zlib_iface Zd_h_ifaceA TopA_start.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require TopA_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts Require Import HaltsOkr TopA_cert_okr.

Theorem halts_asan_okr : forall S, okr_codes S -> forall R : zrepsA, zlib_okDA RTA R ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg S
    (mkImage Tgt_example_dict_fuzzer_asan.M.loaded_segments Tgt_example_dict_fuzzer_asan.M.init_pc Tgt_example_dict_fuzzer_asan.M.phdrs).
Proof.
  intros S HS R ZOK en inp Hve Hvi.
  exact (halts_asan_rc_lim_okr S HS TopA_final.RCA (TopA_final.fuzz_one_zdA R ZOK) ck_unused_i
           source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
