(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_zlib_infl_closed.v,
   SHA-256 44e670e30e0292d88511548327a637ff7dacf77a1662f0bee6171fafba7f21bd, with the same code but for load lines. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import ZApi. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocU Require Import RMalloc_iface RMalloc_ifaceP RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Zlib_iface Drv_kit Z_irep Z_infl_iface Zg_infl_iface Z_infl_t_iface Zg_infl_t_iface Z_infl_defs Zg_infl_defs Zg_zlib_iface Zg_updwin_iface Zg_infl_arms Zg_infl_arms_have Zg_inflate_ok Z_iinit Z_iend Z_itab Zg_adler32 Zg_updwin Zg_inffast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
  (* [comment removed for export] *)
  Let ARMS : arms_okg 0 :=
    arms_okg_of 0 ltac:(lia) inflate_table_proof inflate_fast_g adler32_g.

  (* [comment removed for export] *)
  Theorem inflate_proofG : forall R : zreps, zr_i R = zr_i_def -> inflate_stmtG R.
  Proof.
    intros R ER.
    exact (inflate_okG rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof
             ARMS adler32_g updwin_have_g updwin_ret_block_g R ER).
  Qed.

  (* [comment removed for export] *)
  Theorem zlib_infl_closedG : forall R : zreps, zr_i R = zr_i_def ->
    inflateInit_stmt R /\ inflate_stmtG R /\ inflateEnd_stmt R.
  Proof.
    intros R ER. split; [|split].
    - exact (inflateInit_ok rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof R ER).
    - exact (inflate_proofG R ER).
    - exact (inflateEnd_ok rfree_spec_proof RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof R ER).
  Qed.

End WithCeiling0.
