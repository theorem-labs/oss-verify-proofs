(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibRepWin.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

   
  Definition LR_LBL_REL_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block), librep m d ps LA LBL -> LibBlkMap.lbl_rel (d_blocks d) LBL.

  

  Definition LR_WIN_GET_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL LA0 : list block) (p4 : bptr) (A4 : Z) (b3 b2 b1 : block),
      librep m d ps LA LBL -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      rw_cells psegsS m (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WIN)) (to_bytes (arr_slice (zt_win (d_t d)) 0 (Z.of_N SC_WIN)))]
      /\ arr_len (zt_win (d_t d)) = Z.of_N SC_WIN /\ (forall j, 0 <= arr_get (zt_win (d_t d)) j < 256).

   
  Definition LR_WIN_SET_stmt : Prop :=
    forall (stH : PState) (LB : list block) (m m' : mem) (d : DS) (ps : list Z) (LA LBL LA0 : list block) (p4 : bptr) (A4 : Z)
           (b3 b2 b1 : block) (w : arr),
      librep m d ps LA LBL -> RHEAP stH (LB ++ LA ++ LBL) m -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> arena_blocks_of d LA ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
                 ~ (A4 + 16 <= a < A4 + 16 + Z.of_N SC_WIN) -> m' (wa a) = m (wa a)) ->
      rw_cells psegsS m' (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WIN)) (to_bytes (arr_slice w 0 (Z.of_N SC_WIN)))] ->
      arr_len w = Z.of_N SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
      librep m' (sd_t d (zt_set_win (d_t d) w)) ps LA LBL.
End LibRepWin.
