(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 13 of its 21 lines of code are new or changed and 271 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_trees_iface Z_defl_iface Z_trees_closedA Z_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zg_defl_ifaceA Zg_readbufA Zg_fwA Zg_slowA Zg_stoA Zg_deflA Zg_defl_closedA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_defl_iface2A Zg_fastA Zg_defl2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED2.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Theorem deflate_fast_closedG : deflate_fast_cpsG RT.
Proof. exact (deflate_fast_proofG RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (flush_pending_closedG RT RC)). Qed.

Theorem deflate_in_closedG2 : deflate_in_cpsG2 RT.
Proof.
  exact (deflate_in_proofG2 RT AF (flush_pending_closedG RT RC) (deflate_stored_closedG RT RC) deflate_fast_closedG (deflate_slow_closedG RT RC)).
Qed.

End CLOSED2.
