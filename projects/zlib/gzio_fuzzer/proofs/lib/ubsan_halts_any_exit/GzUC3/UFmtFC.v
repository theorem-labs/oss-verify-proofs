(* SPDX-License-Identifier: MIT *)
(** * GzUC3.UFmtFC — U6: the harness's "%f" and "%c" formats as GzC3/GzPrintf's [fmt_at] on gzio's
    UBSan image, U8 premises [FMTF] / [FMTC] (GzUH/UHarnessCase11, UHarnessCases, UHarnessTop)

    With patch 743 on Spec/PrintfModel ([conv_type] takes 'c' as an int and 'e' 'f' 'g' 'E' 'F' 'G' as
    a double), printf's first pass accepts both formats, so the proof is GzUH's [fmt_d_at] / [fmt_s_at] (and plain
    [fmt_f_at] / [fmt_c_at] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCase11.v) at the UBSan build's addresses 0x107cc / 0x107d0. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage.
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
