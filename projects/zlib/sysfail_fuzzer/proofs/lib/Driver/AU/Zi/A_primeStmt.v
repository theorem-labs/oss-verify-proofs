(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_leafStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Definition A_IPR : Z := AddrAUS.f_inflatePrime.                         

Section Stmts.
Context {rc : runConstT}.



Definition apr_ok (bits sb : Z) : Prop := bits <= 0 \/ (bits <= 16 /\ sb + bits <= 32).
Definition apr_hold (hold sb bits value : Z) : Z :=
  if bits =? 0 then hold else if bits <? 0 then 0
  else (hold + (Z.land value (2 ^ bits - 1) * 2 ^ sb) mod 2 ^ 32) mod 2 ^ 64.
Definition apr_bits (sb bits : Z) : Z := if bits =? 0 then sb else if bits <? 0 then 0 else sb + bits.
Definition aprA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S bits value : Z) (Q : machine_state -> Prop)
         (m : mem) (zah zfh mode hold sb : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    alfA_geo sp lo pv S -> alfA_fp RNG sp pv S -> stk psegsAUS m lo sp -> mem_inv psegsAUS m -> rt_cellsA m ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegsAUS m (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 sb)] -> 0 <= hold < 2 ^ 64 ->
    0 <= sb < 64 ->    
    - 2 ^ 31 <= bits < 2 ^ 31 -> - 2 ^ 31 <= value < 2 ^ 31 ->
    (~ apr_ok bits sb ->
     forall (m' : mem) (t0 t1 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' -> stk psegsAUS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    (apr_ok bits sb ->
     forall (m' : mem) (t0 t1 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp); (S + 96, S + 108)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' ->
       stk psegsAUS m' lo sp -> alfA_live m' pv S zah zfh mode ->
       rw_cells psegsAUS m' (S + 96) [C8 (Z_to_bv 64 (apr_hold hold sb bits value)); C4 (Z_to_bv 64 (apr_bits sb bits))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 x7 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) x13 x14 x15
               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IPR) fc None m (seg_rom psegsAUS)).
End Stmts.
