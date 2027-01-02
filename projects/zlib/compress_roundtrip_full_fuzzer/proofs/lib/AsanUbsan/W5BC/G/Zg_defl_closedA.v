(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_closedA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_closedA.v from live:BOBb/Zg_defl_closedA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_closedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_readbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_slowA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBB.Zg_crc32_ifaceB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzCrcA.CrcB_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.























Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis RC : rt_contractsV RT.

Let AF : art_facts RT := rcv_facts RT RC.
Let MCPY : memcpy_icontractV RT e_asan_memcpy := rcv_asan_memcpy RT RC.
Let MSET : memset_icontractV RT e_asan_memset := rcv_asan_memset RT RC.
(** The B image's crc32 (read_buf's wrap-2 arm): GzCrcB. *)
Let CRC32 : Zg_crc32_ifaceB.crc32_specB RT := CrcB_wrap.crc32_specB_iface RT AF.

Theorem tr_stored_block_closedG : tr_stored_block_cpsAg RT.
Proof. exact (tr_stored_block_closedA RT RC). Qed.

Theorem flush_pending_closedG : flush_pending_cpsA RT.
Proof. exact (flush_pending_proofA RT AF (tr_flush_bits_closedA RT RC) MCPY). Qed.

Theorem fill_window_closedG : fill_window_cpsG RT.
Proof. exact (fill_window_proofG RT AF MCPY MSET adler32_gA CRC32). Qed.

Theorem read_buf_out_closedG : read_buf_out_cpsB RT.
Proof. exact (read_buf_out_proofB RT AF adler32_gA CRC32 MCPY). Qed.

Theorem read_buf_win_closedG : read_buf_win_cpsB RT.
Proof. exact (read_buf_win_proofB RT AF adler32_gA CRC32 MCPY). Qed.

Theorem deflate_stored_closedG : deflate_stored_cpsA RT.
Proof. exact (deflate_stored_proofB RT AF tr_stored_block_closedG flush_pending_closedG MCPY read_buf_out_closedG read_buf_win_closedG). Qed.

Theorem deflate_slow_closedG : deflate_slow_cpsG RT.
Proof. exact (deflate_slow_proofG RT AF fill_window_closedG (tr_flush_block_closedA RT RC) flush_pending_closedG). Qed.

End CLOSED.
