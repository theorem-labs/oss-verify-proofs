(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_zrdA Z_trees_iface Z_defl_iface
  Z_cboundA Z_dinitA3 Z_dendA Zg_defl_iface2A Zg_defl_closed2A Zs_deflateA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis TRINIT : tr_init_cpsA RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.

Let AF : art_facts RT := rc_facts RT RC.

Theorem zlib_defl_ofA : forall R : zrepsA, Zlib_iface.zr_dA R = Z_zrdA.zr_dA ->
  compressBound_stmtA /\ deflateInit_cpsA RT R /\ deflate_cpsA RT R /\ deflateEnd_cpsA RT R.
Proof using RC AXF TRINIT TRFB TRFBLK.
  intros R RD.
  split; [exact compressBound_proofA|].
  split; [exact (deflateInit_proofA RT AF AXF (rc_malloc RT RC) (rc_asan_memset RT RC) TRINIT R RD)|].
  split; [exact (deflate_proofG2A RT AF (deflate_in_closedG2 RT RC) R RD)|].
  exact (deflateEnd_proofA RT AF AXF (rc_free RT RC) R RD).
Qed.
End CLOSED.
