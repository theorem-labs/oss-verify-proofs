(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 c279dc71b943e3e7713ffebdcce99c30 *)
                                                  
(** * GzW.Crc32Null: crc32(crc, Z_NULL, len) on gzio_fuzzer's image returns 0
(* reloc_lits: moved to the unpatched link (inv3) *)

    crc32 (       ) zero-extends len and tail-calls crc32_z (       ), whose first instruction returns 0 for a
    NULL buffer.  deflate's GZIP_STATE arm and deflateResetKeep at wrap 2 call crc32(0L, Z_NULL, 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition Z_CRC32 : Z := 0x1d554.
Definition Z_CRC32_Z : Z := 0x1cef0.


