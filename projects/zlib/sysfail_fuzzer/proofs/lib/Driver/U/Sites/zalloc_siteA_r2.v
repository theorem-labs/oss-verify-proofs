(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition zgrow_c (c : vmc) (A t : Z) : vmc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena c A (mv_live c + t).

Section ZallocSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Definition zsite_common (F : actxSU) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegsUS m' /\ stk psegsUS m' (ac_lo F) sp /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d)) /\ sbufs_cellsSU m'    
    /\ (forall A0 cs, rw_cells psegsUS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF -> rw_cells psegsUS m' A0 cs)
    /\ presSU F (winVSU F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (vwin_al (ac_sp F + SU_V_OFF)) m m'.

   
  Definition zallocA_post (F : actxSU) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegsUS)
      /\ zsite_common F st st' d LA LBL sp m m' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))    
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried                               
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegsUS m' (ac_sp F + SU_V_OFF) c /\ arena_chain psegsUS m' (mv_arena c) (d_arena d) LA
                          /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + n) /\ a0 = wz (A + 16) /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegsUS m' (ac_sp F + SU_V_OFF) (zgrow_c c A (16 + n)) /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegsUS m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_ok m' d' ((p, A, 16 + n) :: LA)
             /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegsUS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
         end.

   
  Definition zalloc_siteA_r2_body : Prop :=
    forall F (d : DS) st m c LA LBL (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->    
    librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->    
    mem_inv psegsUS m -> rauxv_ok m (ac_ab F) ->
    stk psegsUS m (ac_lo F) sp -> ac_lo F + ZALLOC_STACK <= sp -> sp <= ac_sp F - SU_DS_FRAME -> sp mod 16 = 0 ->
    0 <= n <= 65536 -> frm0 fc ->
    implM psegsUS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zallocA_post F d st c LA LBL m sp n x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
End ZallocSiteA.



Definition zalloc_siteA_r2_stmt {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
  (forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
     d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
  RMallocE.rmalloc_stmt_e -> towrite_stmt ->    
  @zalloc_siteA_r2_body rc librep hp.
