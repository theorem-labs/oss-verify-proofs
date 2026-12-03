(*                             SITE zlibVersion_seg_r2 (RULING R3), from 11-15 D17b/DP/Sp/P_zmisc.v l.78 (zlibVersion_seg), carried to r2.
   r2 plain pin: zlibVersion = auipc a0 ; add a0,a0,<lo> ; ret (3 instructions); the string "1.4" at AddrP.a_zlibVersion_1 (the
   11-15 text named it A_ZVERSION := AddrP.a_compress2_z_1, an 11-15 table name). Nothing else changed. Use as a Section Hypothesis
   named zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
Open Scope Z_scope.

Definition P_ZLIBVERSION : Z := AddrP.f_zlibVersion.
Definition A_ZVERSION : Z := AddrP.a_zlibVersion_1.       (** "1.4" *)

Definition zlibVersion_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A_ZVERSION) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ZLIBVERSION) fc None m (seg_rom psegs)).
