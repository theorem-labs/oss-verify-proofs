(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition A_II : Z := AddrA.f_inflateInit_.                       
 
Definition II_STATE_SIZE : Z := 7176.

 
Definition aii_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].

Section Stmts.
Context {rc : runConstT}.



Definition aiiA_jump : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
         (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31 : word),
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> mem_inv psegs m ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 15) x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrA.f_inflateInit2_) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_II) fc None m (seg_rom psegs)).
End Stmts.
