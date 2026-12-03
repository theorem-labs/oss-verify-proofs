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

Definition SU_SLOT_FORGET : Z := AddrUS.f_slot_forget.

 
Definition slot_is (hs : list (Z * Z * Z)) (i kind p : Z) : Prop :=
  exists n, nth_error hs (Z.to_nat i) = Some (kind, p, n).

Definition U_slot_forget_SU_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA kind p : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegsUS m ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 ->
   
  ((forall i, 0 <= i < 16 -> ~ slot_is (mv_h v) i kind p) ->
   forall (y10 y13 y14 y15 y16 y17 y5 y6 : word),
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 y10 (Z_to_bv 64 kind) (Z_to_bv 64 p) y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
   
  (forall i, 0 <= i < 16 -> slot_is (mv_h v) i kind p -> (forall j, 0 <= j < i -> ~ slot_is (mv_h v) j kind p) ->
   forall (m' : word -> option byte) (y10 y13 y14 y15 y16 y17 y5 y6 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat i) (mv_h v) ++ hzero :: skipn (S (Z.to_nat i)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * i, vA + VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 y10 (Z_to_bv 64 kind) (Z_to_bv 64 p) y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_SLOT_FORGET) fc None m (seg_rom psegsUS)).
