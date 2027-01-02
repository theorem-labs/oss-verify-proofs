(*                             SITE zlibCompileFlags_seg_r2 (RULING R3), from 11-15 D17b/DP/Sp/P_zmisc.v l.87 (zlibCompileFlags_seg), carried
   to r2. r2 plain pin: zlibCompileFlags = li a0,169 ; ret (ZApiMisc.zlibCompileFlags_m = 169). Nothing changed but the table.
   Use as a Section Hypothesis named zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZApiMisc.
Open Scope Z_scope.

Definition P_ZLIBFLAGS : Z := AddrP.f_zlibCompileFlags.

Definition zlibCompileFlags_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ZApiMisc.zlibCompileFlags_m) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ZLIBFLAGS) fc None m (seg_rom psegs)).
