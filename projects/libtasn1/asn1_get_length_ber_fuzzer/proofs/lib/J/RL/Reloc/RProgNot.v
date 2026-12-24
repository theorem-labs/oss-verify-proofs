(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: module names. *)
(* Modified by KAI-YUE, 2026-12: module names. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
Unset Lia Cache.

Notation PI_Auipc o a1 a2 s r := (cons (o%Z, (Auipc a1 a2, s%Z)) r) (only parsing).
Notation PI_Branch_BC_EQ o a1 a2 a3 s r := (cons (o%Z, (Branch BC_EQ a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Branch_BC_GE o a1 a2 a3 s r := (cons (o%Z, (Branch BC_GE a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Branch_BC_GEU o a1 a2 a3 s r := (cons (o%Z, (Branch BC_GEU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Branch_BC_LT o a1 a2 a3 s r := (cons (o%Z, (Branch BC_LT a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Branch_BC_LTU o a1 a2 a3 s r := (cons (o%Z, (Branch BC_LTU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Branch_BC_NE o a1 a2 a3 s r := (cons (o%Z, (Branch BC_NE a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_CsrI_CSR_RS o a1 a2 a3 s r := (cons (o%Z, (CsrI CSR_RS a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Csr_CSR_RS o a1 a2 a3 s r := (cons (o%Z, (Csr CSR_RS a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Csr_CSR_RW o a1 a2 a3 s r := (cons (o%Z, (Csr CSR_RW a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Ecall o s r := (cons (o%Z, (Ecall, s%Z)) r) (only parsing).
Notation PI_FLoad_FMT_D o a1 a2 a3 s r := (cons (o%Z, (FLoad FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_FLoad_FMT_S o a1 a2 a3 s r := (cons (o%Z, (FLoad FMT_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_FStore_FMT_D o a1 a2 a3 s r := (cons (o%Z, (FStore FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_FStore_FMT_S o a1 a2 a3 s r := (cons (o%Z, (FStore FMT_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fari_F_MUL_FMT_D o a1 a2 a3 a4 s r := (cons (o%Z, (Fari F_MUL FMT_D a1 a2 a3 a4, s%Z)) r) (only parsing).
Notation PI_Fari_F_MUL_FMT_S o a1 a2 a3 a4 s r := (cons (o%Z, (Fari F_MUL FMT_S a1 a2 a3 a4, s%Z)) r) (only parsing).
Notation PI_Fari_F_SUB_FMT_D o a1 a2 a3 a4 s r := (cons (o%Z, (Fari F_SUB FMT_D a1 a2 a3 a4, s%Z)) r) (only parsing).
Notation PI_Fcmp_F_EQ_FMT_D o a1 a2 a3 s r := (cons (o%Z, (Fcmp F_EQ FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcmp_F_LE_FMT_D o a1 a2 a3 s r := (cons (o%Z, (Fcmp F_LE FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcmp_F_LE_FMT_S o a1 a2 a3 s r := (cons (o%Z, (Fcmp F_LE FMT_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcmp_F_LT_FMT_D o a1 a2 a3 s r := (cons (o%Z, (Fcmp F_LT FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcmp_F_LT_FMT_S o a1 a2 a3 s r := (cons (o%Z, (Fcmp F_LT FMT_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcvt_FC_D_FC_S o a1 a2 a3 s r := (cons (o%Z, (Fcvt FC_D FC_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcvt_FC_D_FC_W o a1 a2 a3 s r := (cons (o%Z, (Fcvt FC_D FC_W a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcvt_FC_S_FC_W o a1 a2 a3 s r := (cons (o%Z, (Fcvt FC_S FC_W a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcvt_FC_W_FC_D o a1 a2 a3 s r := (cons (o%Z, (Fcvt FC_W FC_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fcvt_FC_W_FC_S o a1 a2 a3 s r := (cons (o%Z, (Fcvt FC_W FC_S a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fmv_FMV_F_X_FMT_D o a1 a2 s r := (cons (o%Z, (Fmv FMV_F_X FMT_D a1 a2, s%Z)) r) (only parsing).
Notation PI_Fmv_FMV_F_X_FMT_S o a1 a2 s r := (cons (o%Z, (Fmv FMV_F_X FMT_S a1 a2, s%Z)) r) (only parsing).
Notation PI_Fmv_FMV_X_F_FMT_D o a1 a2 s r := (cons (o%Z, (Fmv FMV_X_F FMT_D a1 a2, s%Z)) r) (only parsing).
Notation PI_Fmv_FMV_X_F_FMT_S o a1 a2 s r := (cons (o%Z, (Fmv FMV_X_F FMT_S a1 a2, s%Z)) r) (only parsing).
Notation PI_Fsgnj_F_SGNJX_FMT_D o a1 a2 a3 s r := (cons (o%Z, (Fsgnj F_SGNJX FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Fsgnj_F_SGNJ_FMT_D o a1 a2 a3 s r := (cons (o%Z, (Fsgnj F_SGNJ FMT_D a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Jal o a1 a2 s r := (cons (o%Z, (Jal a1 a2, s%Z)) r) (only parsing).
Notation PI_Jalr o a1 a2 a3 s r := (cons (o%Z, (Jalr a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ1_false o a1 a2 a3 s r := (cons (o%Z, (Load SZ1 false a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ1_true o a1 a2 a3 s r := (cons (o%Z, (Load SZ1 true a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ2_false o a1 a2 a3 s r := (cons (o%Z, (Load SZ2 false a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ2_true o a1 a2 a3 s r := (cons (o%Z, (Load SZ2 true a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ4_false o a1 a2 a3 s r := (cons (o%Z, (Load SZ4 false a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ4_true o a1 a2 a3 s r := (cons (o%Z, (Load SZ4 true a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Load_SZ8_true o a1 a2 a3 s r := (cons (o%Z, (Load SZ8 true a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Lr_AW_true_true o a1 a2 s r := (cons (o%Z, (Lr AW true true a1 a2, s%Z)) r) (only parsing).
Notation PI_Lui o a1 a2 s r := (cons (o%Z, (Lui a1 a2, s%Z)) r) (only parsing).
Notation PI_Mul32_M_DIV o a1 a2 a3 s r := (cons (o%Z, (Mul32 M_DIV a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul32_M_DIVU o a1 a2 a3 s r := (cons (o%Z, (Mul32 M_DIVU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul32_M_MUL o a1 a2 a3 s r := (cons (o%Z, (Mul32 M_MUL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul32_M_REMU o a1 a2 a3 s r := (cons (o%Z, (Mul32 M_REMU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul_M_DIVU o a1 a2 a3 s r := (cons (o%Z, (Mul M_DIVU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul_M_MUL o a1 a2 a3 s r := (cons (o%Z, (Mul M_MUL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Mul_M_MULHU o a1 a2 a3 s r := (cons (o%Z, (Mul M_MULHU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op32_ALU_ADD o a1 a2 a3 s r := (cons (o%Z, (Op32 ALU_ADD a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op32_ALU_SLL o a1 a2 a3 s r := (cons (o%Z, (Op32 ALU_SLL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op32_ALU_SRL o a1 a2 a3 s r := (cons (o%Z, (Op32 ALU_SRL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op32_ALU_SUB o a1 a2 a3 s r := (cons (o%Z, (Op32 ALU_SUB a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm32 o a1 a2 a3 s r := (cons (o%Z, (OpImm32 a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_ADD o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_ADD a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_AND o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_AND a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_OR o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_OR a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_SLT o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_SLT a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_SLTU o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_SLTU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_OpImm_ALU_XOR o a1 a2 a3 s r := (cons (o%Z, (OpImm ALU_XOR a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_ADD o a1 a2 a3 s r := (cons (o%Z, (Op ALU_ADD a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_AND o a1 a2 a3 s r := (cons (o%Z, (Op ALU_AND a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_OR o a1 a2 a3 s r := (cons (o%Z, (Op ALU_OR a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_SLL o a1 a2 a3 s r := (cons (o%Z, (Op ALU_SLL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_SLT o a1 a2 a3 s r := (cons (o%Z, (Op ALU_SLT a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_SLTU o a1 a2 a3 s r := (cons (o%Z, (Op ALU_SLTU a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_SRL o a1 a2 a3 s r := (cons (o%Z, (Op ALU_SRL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_SUB o a1 a2 a3 s r := (cons (o%Z, (Op ALU_SUB a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Op_ALU_XOR o a1 a2 a3 s r := (cons (o%Z, (Op ALU_XOR a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Sc_AW_true_true o a1 a2 a3 s r := (cons (o%Z, (Sc AW true true a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm32_ALU_SLL o a1 a2 a3 s r := (cons (o%Z, (ShiftImm32 ALU_SLL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm32_ALU_SRA o a1 a2 a3 s r := (cons (o%Z, (ShiftImm32 ALU_SRA a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm32_ALU_SRL o a1 a2 a3 s r := (cons (o%Z, (ShiftImm32 ALU_SRL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm_ALU_SLL o a1 a2 a3 s r := (cons (o%Z, (ShiftImm ALU_SLL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm_ALU_SRA o a1 a2 a3 s r := (cons (o%Z, (ShiftImm ALU_SRA a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_ShiftImm_ALU_SRL o a1 a2 a3 s r := (cons (o%Z, (ShiftImm ALU_SRL a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Store_SZ1 o a1 a2 a3 s r := (cons (o%Z, (Store SZ1 a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Store_SZ2 o a1 a2 a3 s r := (cons (o%Z, (Store SZ2 a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Store_SZ4 o a1 a2 a3 s r := (cons (o%Z, (Store SZ4 a1 a2 a3, s%Z)) r) (only parsing).
Notation PI_Store_SZ8 o a1 a2 a3 s r := (cons (o%Z, (Store SZ8 a1 a2 a3, s%Z)) r) (only parsing).
