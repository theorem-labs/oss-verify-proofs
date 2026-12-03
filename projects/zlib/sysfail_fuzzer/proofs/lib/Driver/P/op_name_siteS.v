(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.    
Import ListNotations.
Open Scope Z_scope.

Definition S_DSL_OP_NAME : Z := AddrPS.f_dsl_op_name.

Definition P_dsl_op_name_S_post (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (op : N) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 : word) (A : Z),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m (seg_rom psegsS)
    /\ 0 <= A /\ ro_bytes psegsS A (map (Z_to_bv 8) (DslZlibDS.op_nameS op ++ [0]))
    /\ Pf_iface.str_static A (DslZlibDS.op_nameS op) = true.    

Definition P_dsl_op_name_S_stmt : Prop :=
  forall (op : N) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (28 <= op <= 58)%N ->
  mem_inv psegsS m ->    
  evt psegsS (P_dsl_op_name_S_post x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc op m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_N op)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DSL_OP_NAME) fc None m (seg_rom psegsS)).
