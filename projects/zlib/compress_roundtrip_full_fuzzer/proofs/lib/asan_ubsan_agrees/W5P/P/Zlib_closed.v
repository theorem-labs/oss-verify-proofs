(* w5-carry r2 (unit-d): P/Zlib_closed.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prog ZApi ZInst ZApiC ZInstC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RF_free_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_trees_closed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_zlib_infl_closed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_dinit_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_dinitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_dinitG_dflt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_defl_iface2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_defl_closed2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zc_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zc_deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zc_dapi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zc_iend.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition zR : zreps :=
  mkZreps Zc_zrd.zr_dC Z_irep.zr_i_def Zc_zrd.zr_dC_frame Z_irep.zr_i_def_frame Zc_zrd.zr_dC_stream Z_irep.zr_i_def_stream.

Theorem zlib_closed : zlib_okC zR.
Proof.
  destruct (zlib_infl_closedG zR eq_refl) as (II & INF & _).
  unfold zlib_okC. split; [| split; [| split; [| split; [exact II| split; [exact INF|]]]]].
  - exact (deflateInit_proofC (deflateInit_proofG rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof
                                 RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_closed)
                              (deflateInit_proofG_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof
                                 RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_closed) zR eq_refl).
  - exact (deflate_proofC deflate_in_g2 zR eq_refl).
  - exact (deflateEnd_proofC rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_frame_proof zR eq_refl).
  - exact (inflateEnd_okX rfree_spec_proof RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof zR eq_refl).
Qed.

End WithCeiling0.

Theorem zlib_closed_all : forall (CE__ : Ceiling) (RN__ : RunRnd), @zlib_okC CE__ RN__ (@zR CE__).
Proof. intros. apply zlib_closed. Qed.
