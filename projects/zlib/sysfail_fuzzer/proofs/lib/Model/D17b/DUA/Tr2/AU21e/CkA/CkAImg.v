(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Export AImg.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition ACK_CRC32Z    : Z := AddrA.f_crc32_z.
Definition ACK_CRC32     : Z := AddrA.f_crc32.
Definition ACK_COMBINE   : Z := AddrA.f_crc32_combine.
Definition ACK_GEN       : Z := AddrA.f_crc32_combine_gen.
Definition ACK_OP        : Z := AddrA.f_crc32_combine_op.
Definition ACK_ADLER32Z  : Z := AddrA.f_adler32_z.
Definition ACK_ADLER32   : Z := AddrA.f_adler32.
Definition ACK_ADLCOMB   : Z := AddrA.f_adler32_combine.
 
Definition ACK_REPORT_LOAD1 : Z := AddrA.f___asan_report_load1.
Definition ACK_REPORT_LOAD4 : Z := AddrA.f___asan_report_load4.
Definition ACK_ASSERT_FAIL  : Z := AddrA.f___assert_fail.
