(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_closed4B.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_closed4B.v md5                                  *)
(*              (       , BOBb G4 top, DE-GUARDED to the unguarded W5B tier): W5B/BOBB/Zg_defl_closed4B.v from live:BOBb/Zg_defl_closed4B.v, source md5                                  *)
(** * B.Zg_defl_closed4B: B's G4B deflate top under the runtime contracts (B2 target (i),             )

    [deflate_in_closedG4B] is [Zg_defl4B.deflate_in_proofG4B] with every callee closed under [rt_contracts], as
    [Zg_defl_closed2A.deflate_in_closedG2] closes the G2 top: flush_pending, deflate_stored, fill_window /
    tr_flush_block (through deflate_fast / deflate_slow), _tr_stored_block, _tr_align ([Zg_tralignB.tr_align_specB])
    and the memset interceptor.  deflate_huff and deflate_rle stay hypotheses: they are port-design-2's /
    gz-deflate-arms-2's GzDAB proofs, plugged in when GzDAB lands. *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_closedA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_closed2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_tralignB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl4B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_Iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.

Section CLOSED4B.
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
