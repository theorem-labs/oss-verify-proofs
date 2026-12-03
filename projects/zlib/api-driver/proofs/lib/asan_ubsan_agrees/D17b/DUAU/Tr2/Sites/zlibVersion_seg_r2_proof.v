(*                       PROOF of the AU site zlibVersion_seg_r2 (sites/au/zlibVersion_seg_r2.v), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2_proof: the three instructions of zlibVersion on the
   r2 AU pin (auipc ; add ; ret), walked with the footprint step kit (DUA/Sp/FpKitA, re-exporting LibA/StepF); no memory access. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zlibVersion_seg_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit *)
Open Scope Z_scope.

Theorem zlibVersion_seg_r2_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
  intros until x31. intros K.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.A_ZLIBVERSION,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.A_ZVERSION in *.
  zstep. zstep. zstep. exact K.
Qed.
