(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_trees_iface Z_defl_iface Z_trees_closedA Z_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zg_defl_ifaceA Zg_readbufA Zg_fwA Zg_slowA Zg_stoA Zg_deflA Zg_defl_closedA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_iface2A Zg_fastA Zg_defl2A Zg_defl_closed2A Zg_defl_iface3A Zg_defl3A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED3.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MSET : memset_icontract RT e_asan_memset := rc_asan_memset RT RC.

Theorem deflate_in_closedG3 : deflate_in_cpsG3 RT.
Proof.
  exact (deflate_in_proofG3 RT AF (flush_pending_closedG RT RC) (deflate_stored_closedG RT RC) (deflate_fast_closedG RT RC)
           (deflate_slow_closedG RT RC) (tr_stored_block_closedG RT RC) MSET).
Qed.

End CLOSED3.
