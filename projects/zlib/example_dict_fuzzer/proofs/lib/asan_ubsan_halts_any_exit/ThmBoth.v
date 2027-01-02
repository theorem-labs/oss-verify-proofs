(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_both.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_example_dict_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_contracts RT_xfacts Zlib_iface Zd_h_ifaceA Zlib_closedD TopB_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Rnd Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ThmBoth () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:TopB_final9base_bothC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zlib_closedD3RDAc89OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit7ThmBoth4ZOKBc89OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit7ThmBoth5IMPLPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:TopB_final@base_both_pinned".
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition IMPLP : impl_P_stmt := P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all.

Definition ZOKB : zlib_okDA RTA RDA := zlib_closedDA RTA TopB_final.RCA rta_art_xfacts.

Theorem base_both_budgets :
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
ltac2:(KReplay.run1 (kr_t_ThmBoth ()) [] "p;3g0000j30Tg001Qg002ng004E30o"). Qed.

Theorem base_both :
  strong_universal_error_free_T_scfg FOCore.alloc_forced_cfg
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
ltac2:(KReplay.run1 (kr_t_ThmBoth ()) [] "p;3g005]j30Tg001Qg002ng004E30o"). Qed.
