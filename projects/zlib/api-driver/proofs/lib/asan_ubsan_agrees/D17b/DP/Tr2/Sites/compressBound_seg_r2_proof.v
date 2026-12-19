From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Length LengthSite.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import compressBound_seg_r2.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof. exact Length.small. Qed.

Theorem compressBound_seg_r2 : compressBound_seg_r2_stmt.
Proof.
  LengthSite.prove ltac:(unfold P_COMPRESSBOUND; do 10 zstep) ltac:(fun _ => zstep).
Qed.

Print Assumptions compressBound_seg_r2.
