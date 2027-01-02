(*                               for        (        R3.4,    ,    ): PROOF of the UBSan (DU) SITE zlibVersion_seg_r2 (statement by
            ,                                       md5                                 ). Port of 11-15 w2
   D17b/DU/Sp/U_zmisc.v:98-104 (zlibVersion_seg), the same three steps. r2 UBSan pin: zlibVersion = [auipc a0] ;
   [add a0,a0,<lo>] ; [ret]. The statement module is OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zlibVersion_seg_r2 (   ,    ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zlibVersion_seg_r2.
Open Scope Z_scope.

Theorem zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
Proof.
  unfold zlibVersion_seg_r2_stmt. intros until x31. intros K. unfold U_ZLIBVERSION, A_ZVERSION in *.
  zstep. zstep. zstep. exact K.
Qed.

Print Assumptions zlibVersion_seg_r2.
