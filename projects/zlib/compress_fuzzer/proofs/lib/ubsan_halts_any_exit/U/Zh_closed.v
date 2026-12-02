(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ITree Nodes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface RMalloc_ifaceP RCalloc_iface RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Stdio_iface Printf_stdio_iface Printf_closed Zlib_iface Drv_kit Z_cbound
  Zc_iface Zc_compress2 Zc_uncompress2 Zc_uncompress Zc_fuzz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
(* the proof's own hypotheses (R, ZOK, CALLOC, C2, U2, UNC) by [eassumption], the closed library facts by name *)
Local Ltac zh_premise :=
  first [ eassumption | exact compressBound_proof | exact rmalloc_spec | exact rfree_spec_proof | exact RHEAP_frame_proof
        | exact RHEAP_block_range_proof | exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof
        | (match goal with |- ?G => idtac "DBG-GOAL:" G end; fail) ].

Theorem rfuzz_one_of_zlib : forall R : zreps, zlib_okC R -> rcalloc_stmt -> rfuzz_oneC_stmt.
Proof.
  intros R ZOK CALLOC.
  assert (C2 : rcompress2_stmt) by (eapply compress2_proof; zh_premise).
  assert (U2 : runcompress2_stmt) by (eapply uncompress2_proof; zh_premise).
  assert (UNC : runcompress_stmt) by (eapply uncompress_proof; zh_premise).
  eapply fz_main; zh_premise.
Qed.
End WithCeiling0.
