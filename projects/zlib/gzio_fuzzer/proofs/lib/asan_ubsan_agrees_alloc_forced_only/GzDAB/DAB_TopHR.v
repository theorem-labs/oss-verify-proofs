(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface ZA_kit Z_trees_iface Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_ifaceA Zg_fwA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_TrAlign DAB_Stmt4 DAB_Top4 DAB_HfTop DAB_RlTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt DAB_ParTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.

Theorem deflate_in_proofG4_hr : forall RT, art_facts RT -> fill_window_cpsG RT -> tr_flush_block_cpsE RT ->
  flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT -> memset_icontract RT e_asan_memset ->
  deflate_in_cpsG4 RT.
Proof.
  intros RT AF HFW TRFBLK HFP HSTO HFAST HSLOW HTA HTSB MSET.
  exact (deflate_in_proofG4 RT AF HFP HSTO HFAST HSLOW (deflate_huff_proofA RT AF HFW TRFBLK HFP)
           (deflate_rle_proofA RT AF HFW TRFBLK HFP) HTA HTSB MSET).
Qed.

(** fill_window closed by G's B/Zg_fwA *)
Theorem deflate_in_proofG4_hrw : forall RT, art_facts RT -> memcpy_icontract RT e_asan_memcpy ->
  memset_icontract RT e_asan_memset -> adler32_specA -> tr_flush_block_cpsE RT ->
  flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT ->
  deflate_in_cpsG4 RT.
Proof.
  intros RT AF MCPY MSET ADL TRFBLK HFP HSTO HFAST HSLOW HTA HTSB.
  exact (deflate_in_proofG4_hr RT AF (fill_window_proofG RT AF MCPY MSET ADL) TRFBLK HFP HSTO HFAST HSLOW HTA HTSB MSET).
Qed.

Theorem deflateParams_proofA_hr : forall RT, art_facts RT -> fill_window_cpsG RT -> tr_flush_block_cpsE RT ->
  flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT -> memset_icontract RT e_asan_memset ->
  deflateParams_cpsA RT.
Proof.
  intros RT AF HFW TRFBLK HFP HSTO HFAST HSLOW HTA HTSB MSET.
  exact (deflateParams_proofB RT AF MSET (deflate_in_proofG4_hr RT AF HFW TRFBLK HFP HSTO HFAST HSLOW HTA HTSB MSET)).
Qed.

Theorem deflateParams_proofA_hrw : forall RT, art_facts RT -> memcpy_icontract RT e_asan_memcpy ->
  memset_icontract RT e_asan_memset -> adler32_specA -> tr_flush_block_cpsE RT ->
  flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  tr_align_stmtA RT -> tr_stored_block_cpsAg RT ->
  deflateParams_cpsA RT.
Proof.
  intros RT AF MCPY MSET ADL TRFBLK HFP HSTO HFAST HSLOW HTA HTSB.
  exact (deflateParams_proofB RT AF MSET (deflate_in_proofG4_hrw RT AF MCPY MSET ADL TRFBLK HFP HSTO HFAST HSLOW HTA HTSB)).
Qed.
