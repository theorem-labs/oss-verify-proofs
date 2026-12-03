(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

Definition SU_DSL_FILL : Z := AddrUS.f_dsl_fill.

 
Definition dsl_fill_post_SU (x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (Q n : Z) (m : word -> option BvBase.byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option BvBase.byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsUS)
    /\ munch (H_fill.fillW vA Q n) m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (VmCells.set_rng v (H_fill.fb_last (Z.to_nat n) (mv_rng v)))
    /\ rw_cells psegsUS m' Q [CB (Z.to_nat n) (map (Z_to_bv 8) (H_fill.fb_list (Z.to_nat n) (mv_rng v)))].

Definition U_dsl_fill_SU_stmt : Prop :=
  forall (vA : Z) (v : vmc) (Q n : Z) (junk : list BvBase.byte) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  rw_cells psegsUS m Q [CB (Z.to_nat n) junk] -> 0 <= n -> 0 < Q -> (Q + n <= vA \/ vA + VSIZE <= Q) -> mem_inv psegsUS m ->
  evt psegsUS (dsl_fill_post_SU x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v Q n m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DSL_FILL) fc None m (seg_rom psegsUS)).
