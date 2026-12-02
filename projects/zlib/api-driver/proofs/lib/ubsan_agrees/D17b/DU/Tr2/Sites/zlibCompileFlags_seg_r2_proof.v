(*                               for        (        R3.4,    ,    ): PROOF of the UBSan (DU) SITE zlibCompileFlags_seg_r2 (statement by
            ,                                            md5                                 ). Port of 11-15 w2
   D17b/DU/Sp/U_zmisc.v:106-112 (zlibCompileFlags_seg), the same two steps. r2 UBSan pin: zlibCompileFlags = [li a0,169] ; [ret].
   The statement module is OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zlibCompileFlags_seg_r2 (   ,    ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zlibCompileFlags_seg_r2.
Open Scope Z_scope.

Theorem zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
Proof.
  unfold zlibCompileFlags_seg_r2_stmt. intros until x31. intros K. unfold U_ZLIBFLAGS, ZApiMisc.zlibCompileFlags_m in *.
  zstep. zstep. exact K.
Qed.

Print Assumptions zlibCompileFlags_seg_r2.
