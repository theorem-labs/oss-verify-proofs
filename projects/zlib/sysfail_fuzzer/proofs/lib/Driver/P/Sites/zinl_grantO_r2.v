(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zinl_mallocO_r2.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition zgrow_c (c : vmc) (A t : Z) : vmc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena c A (mv_live c + t).

Section ZinlSiteO_r2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition zsite_common (F : actxS) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegsS m' /\ stk psegsS m' (ac_lo F) sp /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegsS m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsS m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ (forall A0 cs, rw_cells psegsS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF -> rw_cells psegsS m' A0 cs)
    /\ presS F (winVS F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (vwin_al (ac_sp F + S_V_OFF)) m m'.

   
  Definition zinl_grantP (F : actxS) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (st' : PState) (m' : mem) (errv' : word) (p : bptr) (A : Z) : Prop :=
    zsite_common F st st' d LA LBL sp m m' errv'
    /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
    /\ VAT psegsS m' (ac_sp F + S_V_OFF) (zgrow_c c A (16 + n))
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d p (16 + n)) (zgrow_c c A (16 + n)) /\ vm_wf (zgrant d p (16 + n))
    /\ arena_chain psegsS m' A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA)
    /\ scratch_ok m' (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA)
    /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
    /\ rw_cells psegsS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].

  

  Definition zinl_grantO_r2_stmt : Prop :=
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    (forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
       d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
    forall (F : actxS) (d : DS) (st st' : PState) (m m2 m' : mem) (c : vmc) (LA LBL : list block) (errv errv2 : word)
           (sp n : Z) (p : bptr) (A : Z),
      sactx_ok F ->
      VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegsS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
      aef_cells psegsS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegsS m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegsS m -> rauxv_ok m (ac_ab F) ->
      stk psegsS m (ac_lo F) sp -> ac_lo F + ZINL_STACK_P <= sp -> sp <= ac_sp F - S_DS_FRAME -> sp mod 16 = 0 ->
      0 <= n <= 65536 -> d_live d + (16 + n) <= 4194304 ->
       
      zinl_malP (ac_lo F) (ac_ab F) sp n st st' (ac_lb F ++ LA ++ LBL) m m2 p A errv2 ->
       
      munch [(A, A + (16 + n)); (ac_sp F + S_V_OFF + 176, ac_sp F + S_V_OFF + 192)] m2 m' -> wmono psegsS m2 m' -> mem_inv psegsS m' ->
      rw_cells psegsS m' A [C8 (wz (mv_arena c)); C8 (wz (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
      VAT psegsS m' (ac_sp F + S_V_OFF) (zgrow_c c A (16 + n)) ->
      zinl_grantP F d st c LA LBL m sp n st' m' errv2 p A.
End ZinlSiteO_r2.
