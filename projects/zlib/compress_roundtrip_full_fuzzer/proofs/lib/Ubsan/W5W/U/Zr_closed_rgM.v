(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                       md5                                  by                   , then by hand where marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                       md5                                 ; copied; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* unit-d            (W6 restate,          ): copy of                       md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (0 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (M0 inflate bridge): W5R's region-form inflate statement at any totals, closed
   (Zr_probe_rgM.inflate_proofGR_PM's proof, without the      's planted axiom), for the bridge to cite. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_malloc_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_inffast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_inflate_ok_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem inflate_closedGR_PM : forall R : zreps, zr_i R = zr_i_def -> inflate_stmtGR_PM R.
Proof.
  intros R ER.
  exact (inflate_okGR_PM rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof
           inflate_fast_g adler32_g updwin_have_g updwin_ret_block_g R ER).
Qed.

End WithCeiling0.
