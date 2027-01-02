(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_closed4BR.v md5                                  *)
(*              (       , BOBb G4 top, DE-GUARDED to the unguarded W5B tier): W5B/BOBB/Zg_defl_closed4BR.v from live:BOBb/Zg_defl_closed4BR.v, source md5                                  *)
(** * B.Zg_defl_closed4BR: B's deflate top under the runtime contracts alone (B2 target (i),             )

    [deflate_in_closedG4BR] is [Zg_defl_closed4B.deflate_in_closedG4B] with its two arm hypotheses discharged by the
    GzDAB proofs: deflate_huff by port-design-2's [DAB_HfTop.deflate_huff_proofB] and deflate_rle by
    gz-deflate-arms-2's [DAB_RlTop.deflate_rle_proofB], each at the closed fill_window / tr_flush_block / flush_pending. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_closedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_closedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_closed4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlTop.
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

Section CLOSED4BR.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis RC : rt_contractsV RT.

Let AF : art_facts RT := rcv_facts RT RC.

Theorem deflate_in_closedG4BR : deflate_in_cpsG4B RT.
Proof.
  exact (deflate_in_closedG4B RT RC
           (deflate_huff_proofB RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (flush_pending_closedG RT RC))
           (deflate_rle_proofB RT AF (fill_window_closedG RT RC) (tr_flush_block_closedA RT RC) (flush_pending_closedG RT RC))).
Qed.
End CLOSED4BR.
