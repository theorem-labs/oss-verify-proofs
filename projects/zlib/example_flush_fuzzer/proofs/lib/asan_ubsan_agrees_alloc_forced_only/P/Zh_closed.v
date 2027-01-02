(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface RMalloc_ifaceP RCalloc_iface RF_free_spec.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Stdio_iface Printf_stdio_iface Printf_closed F_towrite F_fwrite Zlib_iface Drv_kit Z_cbound
  Zc_iface Zf_stderr Zf_h_sync Zf_h_flush Zf_h_fuzz.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_irepF Zlib_closed.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Theorem rfuzz_one_of_zlib : forall R : zreps, zlib_okC R -> rcalloc_stmt ->
  zf_rinv R -> rfuzz_oneC_stmt.
Proof.
  intros R ZOK CALLOC RINV.
  pose proof (@check_err_proof PState fwritex_stderr_ok stdio_write_flush_ok) as CHK.
  pose proof (@fwrite_diag_proof PState towrite_proof) as FWR.
  pose proof (rtest_flush_proof2 R ZOK CHK RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof) as TFL.
  pose proof (rtest_sync_proof R ZOK CHK FWR RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof RINV) as TSY.
  exact (fz_mainF CALLOC rfree_spec_proof compressBound_proof TFL TSY
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.

(* the hypothesis zf_rinv, for a relation whose inflate member is G's zr_i_defF (P/Z_irepF zr_i_defF_isync) *)
Lemma zf_rinv_of_defF : forall R : zreps, zr_i R = Z_irepF.zr_i_defF -> zf_rinv R.
Proof.
  intros R ER m S LBz is HR. rewrite ER in HR.
  exact (Z_irepF.zr_i_defF_isync m S LBz is HR).
Qed.

(* and at the one rep the zlib closure fixes (the lead's name for it is zRF; the record's is P/Zlib_closed zR) *)
Theorem zf_rinv_zRF : zf_rinv Zlib_closed.zR.
Proof. exact (zf_rinv_of_defF Zlib_closed.zR eq_refl). Qed.
End WithCeiling0.
