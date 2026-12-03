(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
Import ListNotations.
Open Scope Z_scope.

Definition S_DSL_U32 : Z := AddrPS.f_dsl_u32.

 
Definition u32_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := u16_fun fe payload pc0 in
  let '(b, pc2) := u16_fun fe payload pc1 in
  (a + 65536 * b, pc2).

Definition P_dsl_u32_S_post (x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (u32_fun (mv_frame_end v) payload (mv_pc v)))) x11 x12 x13 x14
                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ VAT psegsS m' vA (set_pc v (snd (u32_fun (mv_frame_end v) payload (mv_pc v)))) /\ u8ro psegsS m' (mv_prog v) payload
    /\ stk psegsS m' lo sp.

 
Definition P_dsl_u32_S_stmt : Prop :=
  forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload ->
  stk psegsS m lo sp -> lo + 32 <= sp -> sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsS (P_dsl_u32_S_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DSL_U32) fc None m (seg_rom psegsS)).
