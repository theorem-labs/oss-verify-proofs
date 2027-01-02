(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition P_DSL_HSET_r2 : Z := AddrUS.f_dsl_hset.

Section HsetSiteR2.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition hset_siteA_r2_stmt : Prop :=
    forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle DslZlibS.zobj) (vA p n' : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsUS m vA c -> vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegsUS m ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    evt psegsUS (fun ms' => exists (y5 y6 y7 y10 y15 y16 y17 : word) (m' : word -> option BvBase.byte),
         ms' = MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n') y15 y16 y17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsUS)
         /\ munch [(vA + 192, vA + 576)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
         /\ VAT psegsUS m' vA (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ vmc_wf (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ pws (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n'))) = pws c)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n')
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_HSET_r2) fc None m (seg_rom psegsUS)).
End HsetSiteR2.
