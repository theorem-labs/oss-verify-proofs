(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Zp_trees_iface Zp_defl_iface Zp_trees_closedA Zp_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zgp_defl_ifaceA Zgp_readbufA Zgp_fwA Zgp_slowA Zgp_deflA Zgp_defl_closedA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zgp_defl_iface2A Zgp_fastA Zgp_defl2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED2.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Theorem deflate_fast_closedG : deflate_fast_cpsG RT.
Proof. exact (deflate_fast_proofG RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (flush_pending_closedG RT RC)). Qed.


End CLOSED2.
