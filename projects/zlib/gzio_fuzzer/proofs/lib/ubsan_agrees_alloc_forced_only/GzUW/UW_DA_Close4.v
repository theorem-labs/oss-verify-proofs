(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_drep Z_trees_iface Z_defl_iface Zg_defl_iface Zg_fast_fe
  Zg_defl_iface2 Zg_defl_closed Zg_fast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_defl_iface UW_DA_Stmt UW_DA_TrAlign UW_DA_Path4 UW_DA_Top4
  UW_Hf_top UW_Rl_top.

(** deflate() for any flush 0..5 and strategy 0..4, from the arms U's closed files give *)
Theorem deflate_in_g4_of :
  deflate_stored_stmt -> deflate_fast_stmtg -> deflate_slow_stmtg -> tr_flush_bits_stmt -> fill_window_stmtg ->
  tr_flush_block_stmtE -> deflate_in_stmtg4.
Proof.
  intros HSTO HFAST HSLOW HTFB HFW HTFBE.
  exact (deflate_in_specg4 HSTO HFAST HSLOW HTFB tr_align_g
           (deflate_huff_specgU HFW HTFBE HTFB) (deflate_rle_specgU HFW HTFBE HTFB)).
Qed.

(** closed: U/Zg_defl_closed's stored / slow / _tr_flush_bits / fill_window / _tr_flush_block and U/Zg_fast's fast at
    them *)
Theorem deflate_in_g4 : deflate_in_stmtg4.
Proof.
  exact (deflate_in_g4_of deflate_stored_g (deflate_fast_specg fill_window_g tr_flush_block_gE tr_flush_bits_g)
           deflate_slow_g tr_flush_bits_g fill_window_g
           tr_flush_block_gE).
Qed.
