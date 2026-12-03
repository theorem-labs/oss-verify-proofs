(*                              SITE compressBound_seg_r2, UBSan (DU) twin (        R3,    ,    ; tree path
   D17b/DU/Tr2/Sites/compressBound_seg_r2.v; proof owner       ), from 11-15 D17b/DU/Sp/U_zmisc.v
   l.134 (compressBound_seg), carried to r2          UBSAN (pin                     , lps         ). r2 UBSan pin:
   compressBound = 11 instructions (three shifts, the sum + 13, sltu / neg / or, ret), clobbering a1, a2, a3 (x11, x12, x13)
   as in 11-15. Nothing changed but the table. Plain twin:                              (        ).
   Use as a Section Hypothesis named compressBound_seg_r2 : compressBound_seg_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate.
Open Scope Z_scope.

Definition U_COMPRESSBOUND : Z := AddrU.f_compressBound.

Definition compressBound_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^20 ->
  (forall (y11 y12 y13 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Deflate.compressBound_m n)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc x1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_COMPRESSBOUND) fc None m (seg_rom psegs)).
