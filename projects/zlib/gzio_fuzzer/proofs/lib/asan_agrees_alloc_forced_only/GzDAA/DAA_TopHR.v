(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_TopHR: deflate() and deflateParams on gzio's ASan image with deflate_huff and deflate_rle closed

    [deflate_in_proofG4_hr]: [DAA_Top4.deflate_in_proofG4] with [DAA_HfTop.deflate_huff_proofA] and
    [DAA_RlTop.deflate_rle_proofA]; [deflateParams_proofA_hr]: [DAA_ParTop.deflateParams_proofA] over it.  The
    hypotheses left are deflate's other callees (fill_window, _tr_flush_block, _tr_flush_bits, flush_pending,
    deflate_stored, deflate_fast, deflate_slow, _tr_align, _tr_stored_block) and the runtime's __asan_memcpy /
    __asan_memset contracts. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface ZA_kit Z_trees_iface Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Iface DAA_TrAlign DAA_Stmt4 DAA_Top4 DAA_HfTop DAA_RlTop DAA_ParStmt DAA_ParTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.

Theorem deflate_in_proofG4_hr : forall RT, art_facts RT -> fill_window_cpsG RT -> tr_flush_block_cpsA RT -> tr_flush_bits_stmtA RT ->
  memcpy_icontract RT e_asan_memcpy -> flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT -> memset_icontract RT e_asan_memset ->
  deflate_in_cpsG4 RT.
Proof.
  intros RT AF HFW TRFBLK TRFB MCPY HFP HSTO HFAST HSLOW HTA HTSB MSET.
  exact (deflate_in_proofG4 RT AF TRFB MCPY HFP HSTO HFAST HSLOW (deflate_huff_proofA RT AF HFW TRFBLK TRFB MCPY)
           (deflate_rle_proofA RT AF HFW TRFBLK TRFB MCPY) HTA HTSB MSET).
Qed.

Theorem deflateParams_proofA_hr : forall RT, art_facts RT -> art_xfacts RT -> fill_window_cpsG RT -> tr_flush_block_cpsA RT -> tr_flush_bits_stmtA RT ->
  memcpy_icontract RT e_asan_memcpy -> flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT -> memset_icontract RT e_asan_memset ->
  deflateParams_cpsA RT.
Proof.
  intros RT AF AXF HFW TRFBLK TRFB MCPY HFP HSTO HFAST HSLOW HTA HTSB MSET.
  exact (deflateParams_proofA RT AF AXF MSET (deflate_in_proofG4_hr RT AF HFW TRFBLK TRFB MCPY HFP HSTO HFAST HSLOW HTA HTSB MSET)).
Qed.
