(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
Import ListNotations.
Open Scope Z_scope.

Definition S_DSL_HGET : Z := AddrPS.f_dsl_hget.

 
Definition tr_hget_S_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA sA kind : Z) (v : vmc) (payload : list byte) (sold : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> AddrPS.img_hi <= vA -> vA + 648 <= 2^64 ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= sA ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegsS m sA [C8 sold] -> sA + 8 <= vA -> AddrPS.img_hi <= sA -> 0 <= kind < 2^31 ->
  let b := chb v payload in let v' := set_pc v (chpc v) in
   
  (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = None ->
     VAT psegsS m' vA v' -> rw_cells psegsS m' sA [C8 sold] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
   
  (forall (slot : Z) (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = Some slot ->
     let e := nth (Z.to_nat slot) (mv_h v) hzero in
     VAT psegsS m' vA v' -> rw_cells psegsS m' sA [C8 (Z_to_bv 64 (hnn e))] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hpp e)) (Z_to_bv 64 kind) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 sA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_DSL_HGET) fc None m (seg_rom psegsS)).

 
Definition tr_hget0_S_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA kind : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> AddrPS.img_hi <= vA -> vA + 648 <= 2^64 ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  mv_prog v + mv_prog_len v <= vA ->    
  0 <= kind < 2^31 ->
  let b := chb v payload in let v' := set_pc v (chpc v) in
  (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = None ->
     VAT psegsS m' vA v' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 0) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  (forall (slot : Z) (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = Some slot ->
     let e := nth (Z.to_nat slot) (mv_h v) hzero in
     VAT psegsS m' vA v' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hpp e)) (Z_to_bv 64 kind) (Z_to_bv 64 0) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_DSL_HGET) fc None m (seg_rom psegsS)).
