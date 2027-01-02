(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_closed4B.v md5                                  *)
(*              (       , BOBb G4 top, DE-GUARDED to the unguarded W5B tier): W5B/BOBB/Zg_defl_closed4B.v from live:BOBb/Zg_defl_closed4B.v, source md5                                  *)
(** * B.Zg_defl_closed4B: B's G4B deflate top under the runtime contracts (B2 target (i),             )

    [deflate_in_closedG4B] is [Zg_defl4B.deflate_in_proofG4B] with every callee closed under [rt_contracts], as
    [Zg_defl_closed2A.deflate_in_closedG2] closes the G2 top: flush_pending, deflate_stored, fill_window /
    tr_flush_block (through deflate_fast / deflate_slow), _tr_stored_block, _tr_align ([Zg_tralignB.tr_align_specB])
    and the memset interceptor.  deflate_huff and deflate_rle stay hypotheses: they are port-design-2's /
    gz-deflate-arms-2's GzDAB proofs, plugged in when GzDAB lands. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_closedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_closed2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_tralignB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.

Section CLOSED4B.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis RC : rt_contractsV RT.
Hypothesis HHUFF : deflate_huff_cpsB RT.
Hypothesis HRLE : deflate_rle_cpsB RT.

Let AF : art_facts RT := rcv_facts RT RC.

Theorem deflate_in_closedG4B : deflate_in_cpsG4B RT.
Proof.
  exact (deflate_in_proofG4B RT AF (flush_pending_closedG RT RC) (deflate_stored_closedG RT RC) (deflate_fast_closedG RT RC)
           (deflate_slow_closedG RT RC) HHUFF HRLE (tr_align_specB RT AF) (tr_stored_block_closedG RT RC) (rcv_asan_memset RT RC)).
Qed.
End CLOSED4B.
