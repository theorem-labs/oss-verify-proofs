(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

Definition SU_DSL_HCLEAR : Z := AddrUS.f_dsl_hclear.
Definition SU_HCLR_DEFLATE_END : Z := AddrUS.f_deflateEnd.
Definition SU_HCLR_INFLATE_END : Z := AddrUS.f_inflateEnd.
Definition SU_HCLR_GZCLOSE : Z := AddrUS.f_gzclose.

Definition U_dsl_hclear_seg_SU_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA slot : Z) (v : vmc) (k p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegsUS m ->
  0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
   
  (k = 0 -> forall (y10 y11 y12 : word),
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
   
  (k <> 0 -> k <> 3 -> k <> 4 -> k <> 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
   
  (k = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_HCLR_DEFLATE_END) fc None m' (seg_rom psegsUS))) ->
   
  (k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_HCLR_INFLATE_END) fc None m' (seg_rom psegsUS))) ->
   
  (k = 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_HCLR_GZCLOSE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_DSL_HCLEAR) fc None m (seg_rom psegsUS)).
