(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Zp_trees_iface Zp_defl_iface Zp_trees_closedA Zp_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zgp_defl_ifaceA Zgp_readbufA Zgp_fwA Zgp_slowA Zgp_deflA Zgp_defl_closedA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zgp_defl_iface2A Zgp_fastA Zgp_defl2A Zgp_defl_closed2A Zgp_defl_iface3A Zgp_defl3A Zgp_huffA Zgp_rleA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_defl_closed3A () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B@Zgp_defl_closedACfill_window_closedGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B@Zp_trees_closedAFtr_flush_block_closedAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B@Zgp_defl_closedAEflush_pending_closedGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_huffACdeflate_huff_proofGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8Zgp_rleABdeflate_rle_proofGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZgp_defl_closed2ADdeflate_fast_closedGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B@Zgp_defl_closedADdeflate_slow_closedGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zgp_defl3ABdeflate_in_proofG3c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZgp_defl_closed3ADdeflate_huff_closedGc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZgp_defl_closed3ACdeflate_rle_closedG".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED3.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Theorem deflate_huff_closedG : deflate_huff_cpsG RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_closed3A ()) ["CLOSED3"] "p;2p;5g0000j23Tg001aj22Tg003Uj20Tg005Hj51Tp,2RTR0p,2AFp,2RCR1,3012011001D1o"). Qed.

Theorem deflate_rle_closedG : deflate_rle_cpsG RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_closed3A ()) ["CLOSED3"] "p;2p;5g0000j23Tg001aj22Tg003Uj20Tg0072j51Tp,2RTR0p,2AFp,2RCR1,3012011001D1o"). Qed.

Theorem deflate_in_closedG3 : deflate_in_cpsG3 RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_closed3A ()) ["CLOSED3"] "p;2p;7g003Uj23Tg008Zj22Tg00:Mj20Tg00<?j71Tp,2RTR0p,2AFp,2RCR1,3012011001g00=ig00?\F1o"). Qed.

End CLOSED3.
