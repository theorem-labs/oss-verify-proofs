(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hget.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

Definition SU_DSL_HGET : Z := AddrUS.f_dsl_hget.

 
Definition dsl_hget_post_SU (x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (H_hget.hget_p (H_hget.hget_res v payload kind))) x11 x12 x13
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (set_pc v (u8_pc v)) /\ u8ro psegsUS m' (mv_prog v) payload /\ stk psegsUS m' lo sp
    /\ rw_cells psegsUS m' OA [C8 (H_hget.hget_n (H_hget.hget_res v payload kind) old)].

 
Definition dsl_hget0_post_SU (x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (H_hget.hget_p (H_hget.hget_res v payload kind))) x11 x12 x13
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (set_pc v (u8_pc v)) /\ u8ro psegsUS m' (mv_prog v) payload /\ stk psegsUS m' lo sp.

 
Definition tr_hget_SU_stmt : Prop :=
  forall (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> u8_pre vA v payload ->
  0 <= kind < 2^31 ->
  rw_cells psegsUS m OA [C8 old] -> 0 < OA -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 32 \/ sp <= OA) ->
  (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
  stk psegsUS m lo sp -> lo + 32 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsUS (dsl_hget_post_SU x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload kind lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DSL_HGET) fc None m (seg_rom psegsUS)).

 
Definition tr_hget0_SU_stmt : Prop :=
  forall (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> u8_pre vA v payload ->
  0 <= kind < 2^31 ->
  stk psegsUS m lo sp -> lo + 32 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsUS (dsl_hget0_post_SU x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload kind lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DSL_HGET) fc None m (seg_rom psegsUS)).
