(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
Import ListNotations.
Open Scope Z_scope.

Lemma fmt_f_at_u : fmt_at usegs 67572 FMT_F.
Proof.
  split; [unfold gz_bytes, FMT_F; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_F; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_F, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_c_at_u : fmt_at usegs 67576 FMT_C.
Proof.
  split; [unfold gz_bytes, FMT_C; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_C; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_C, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.
