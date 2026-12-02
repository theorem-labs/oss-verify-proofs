(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zlib_closed.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog ZApi ZInst ZApiC ZInstC ZApiF ZInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface RMalloc_ifaceP RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Zlib_iface Drv_kit Z_zrd Z_trees_iface Z_trees_closed Zc_zrd Zc_iface ZcF_dapi.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zg_defl_iface3 ZcF_dfacts ZcF_deflate Zg_zlib_ifaceF ZcF_infl.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZTaintFF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_irepF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_iinitF Zg_defl_closed3 Zf_isync_top Zg_inflate_okF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition zR : zreps :=
  mkZreps Zc_zrd.zr_dC Z_irepF.zr_i_defF Zc_zrd.zr_dC_frame Z_irepF.zr_i_defF_frame Zc_zrd.zr_dC_stream Z_irepF.zr_i_defF_stream.
Let HG3 : deflate_in_stmtg3 := deflate_in_g3.
Let DRZ3 : DREL_zdc3_stmt := OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z.ZTaintFF.DREL_zdc3.

Theorem zlib_closed : zlib_okC zR.
Proof.
  unfold zlib_okC. split; [| split; [| split; [| split; [| split; [| split]]]]].
  - exact (deflateInit_okF rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof
             RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_closed zR eq_refl).
  - exact (deflate_okF HG3 DRZ3 zR eq_refl).
  - exact (deflateEnd_okF rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_frame_proof zR eq_refl).
  - exact (inflateInit_okF zR (inflateInit_ok_defF rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof
             RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof zR eq_refl)).
  - 
    exact (inflate_okF zR (inflate_proofGF zR eq_refl)).
  -
    exact (inflateSync_proofF zR eq_refl).
  - exact (inflateEnd_okF rfree_spec_proof RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof zR eq_refl).
Qed.

End WithCeiling0.

(* the form ThmAsan l.25 cites: P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all *)
Theorem zlib_closed_all : forall (CE__ : Ceiling) (RN__ : RunRnd), @zlib_okC CE__ RN__ (@zR CE__).
Proof. intros. apply zlib_closed. Qed.
