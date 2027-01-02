(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZA_kit Zp_trees_iface Zp_defl_iface Zp_trees_closedA Zp_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zgp_defl_ifaceA Zgp_fwA Zgp_slowA Zgp_deflA Zgp_defl_closedA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zgp_defl_iface2A Zgp_fastA Zgp_defl2A Zgp_defl_closed2A Zgp_defl_iface3A Zgp_defl3A Zgp_huffA Zgp_rleA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED3.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MCPY : memcpy_icontract RT e_asan_memcpy := rc_asan_memcpy RT RC.

Theorem deflate_huff_closedG : deflate_huff_cpsG RT.
Proof. exact (deflate_huff_proofG RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (tr_flush_bits_closedA RT RC) MCPY). Qed.

Theorem deflate_rle_closedG : deflate_rle_cpsG RT.
Proof. exact (deflate_rle_proofG RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (tr_flush_bits_closedA RT RC) MCPY). Qed.

Theorem deflate_in_closedG3 : deflate_in_cpsG3 RT.
Proof.
  exact (deflate_in_proofG3 RT AF (tr_flush_bits_closedA RT RC) MCPY (flush_pending_closedG RT RC)
           (deflate_fast_closedG RT RC) (deflate_slow_closedG RT RC) deflate_huff_closedG deflate_rle_closedG).
Qed.

End CLOSED3.
