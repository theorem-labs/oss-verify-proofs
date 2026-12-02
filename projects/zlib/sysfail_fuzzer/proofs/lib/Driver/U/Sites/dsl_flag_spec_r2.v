(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition U_DSL_FLAG : Z := AddrUS.f_dsl_flag.

 
Definition flag_bits (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then fst (obyte (mv_frame_end v) payload (mv_pc v)) else mv_bits v.
Definition flag_nbits (v : vmc) : Z := if mv_nbits v =? 0 then 8 else mv_nbits v.
Definition flag_pc (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then snd (obyte (mv_frame_end v) payload (mv_pc v)) else mv_pc v.
 
Definition flag_val (v : vmc) (payload : list byte) : Z := Z.land (flag_bits v payload) 1.
Definition flag_vmc (v : vmc) (payload : list byte) : vmc :=
  set_bits (set_pc v (flag_pc v payload)) (Z.shiftr (flag_bits v payload) 1) (flag_nbits v - 1).

 
Definition flag_ok (v : vmc) : Prop := 0 <= mv_bits v < 256 /\ 0 <= mv_nbits v <= 8.

Definition dsl_flag_post (x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (flag_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 16, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (flag_vmc v payload) /\ u8ro psegsUS m' (mv_prog v) payload /\ stk psegsUS m' lo sp.

 
Definition dsl_flag_spec_stmt_r2 : Prop :=
  forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> u8_pre vA v payload -> flag_ok v ->
  stk psegsUS m lo sp -> lo + 16 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsUS (dsl_flag_post x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FLAG) fc None m (seg_rom psegsUS)).
