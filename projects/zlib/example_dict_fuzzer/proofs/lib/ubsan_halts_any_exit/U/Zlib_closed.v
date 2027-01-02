(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface RMalloc_ifaceP RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Drv_kit Zp_zrd Z_irep Zp_trees_iface Zp_trees_closed Zg_zlib_iface Zg_zlib_ifaceN Zg_zlib_infl_closed Zg_zlib_infl_closedN Zgp_dinit_iface2 Zgp_dinit2G Zgp_defl_iface3 Zgp_defl_closed3 Zd_zrd Zd_iface_infl Zd_isetdict_closed Zd_h_iface Zd_dapi Zd_dbound Zg_adler32 Zgp_defl_closed2 Zd_setdict.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zd_dcall Zh_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflPatD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition zR : zreps :=
  mkZreps Zd_zrd.zr_dD OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Z_irep.zr_i_def (Zp_zrd.zr_d_frame PAT3) OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Z_irep.zr_i_def_frame (Zp_zrd.zr_d_stream PAT3) OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Z_irep.zr_i_def_stream.

Lemma zR_i : zr_i zR = zr_i_def. Proof. reflexivity. Qed.

Theorem zlib_closed_of_setdict : deflateSetDictionary_stmtD zR -> zlib_okD zR.
Proof.
  intros SD.
  destruct (zlib_infl_closedG zR eq_refl) as (II & _ & IE).
  unfold zlib_okD. split; [| split; [exact SD| split; [| split; [| split; [| split; [| split; [exact II| split; [| split; [| exact IE]]]]]]]]].
  - exact (deflateInit2_proofD (deflateInit2_proofG2 rmalloc_spec RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_closed) zR eq_refl).
  - exact (deflateBound_proofD zR eq_refl).
  - exact (deflate_proofD deflate_in_g3 zR eq_refl).
  - exact (deflateEnd_proofD rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_frame_proof zR eq_refl).
  - exact (zr_d_priv_proofD zR eq_refl).
  - exact (inflate_proofGN zR eq_refl).
  - exact (inflateSetDictionary_proof zR eq_refl).
Qed.

Theorem zlib_closedI_of_setdict : deflateSetDictionary_stmtD zR -> zlib_okDI zR.
Proof. intros SD. split; [exact zR_i| exact (zlib_closed_of_setdict SD)]. Qed.

Theorem zlib_closed : zlib_okDI zR.
Proof. exact (zlib_closedI_of_setdict (deflateSetDictionary_proofD zR eq_refl adler32_g fill_window_g)). Qed.
End WithCeiling0.

Theorem zlib_closed_all : forall (CE__ : Ceiling) (RN__ : RunRnd), @zlib_okDI CE__ RN__ (@zR CE__).
Proof. intros. apply zlib_closed. Qed.
