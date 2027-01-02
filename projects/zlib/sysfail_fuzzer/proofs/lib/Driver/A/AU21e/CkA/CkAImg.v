(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Export AImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ACK_CRC32Z    : Z := AddrAS.f_crc32_z.
Definition ACK_CRC32     : Z := AddrAS.f_crc32.
Definition ACK_COMBINE   : Z := AddrAS.f_crc32_combine.
Definition ACK_GEN       : Z := AddrAS.f_crc32_combine_gen.
Definition ACK_OP        : Z := AddrAS.f_crc32_combine_op.
Definition ACK_ADLER32Z  : Z := AddrAS.f_adler32_z.
Definition ACK_ADLER32   : Z := AddrAS.f_adler32.
Definition ACK_ADLCOMB   : Z := AddrAS.f_adler32_combine.

Definition ACK_REPORT_LOAD1 : Z := AddrAS.f___asan_report_load1.
Definition ACK_REPORT_LOAD4 : Z := AddrAS.f___asan_report_load4.
Definition ACK_ASSERT_FAIL  : Z := AddrAS.f___assert_fail.
