(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.                                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
                                                                                                                         
                                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import hput_siteS.                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZMD := (MD PState bptr DslZlibS.zt DslZlibS.zobj).

                                           
Definition P_DEFLATECOPY_S : Z := AddrPS.f_deflateCopy.
                                                                                                       
Definition ZD_TICKS_S : Z := 5.
                                                                                                                          
                                         
Definition DCOPY_DEPTH_S : Z := 16384.

Section DcopyCallSiteS.
  Context {rc : runConstT}.
                                                                                                                          
                                                                         
  Variable zkill_def : zstrm -> deflate_state -> ZMD unit.
  Variable zkill_inf : zstrm -> inflate_state -> ZMD unit.
  Variable zkill_gz : GzStateS.gzst -> ZMD unit.
                                                                                                                        
                                                                                                                    
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

                                                                                                                        
                                                                                                                              
                                                                                                          
  Definition dcopy_postS (F : actxS) (sp : Z) (frame : list cell) (dg : DS) (m : mem) (cg : vmc) (z : zstrm) (hnv pd : Z)
      (errv : word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : (option deflate_state * Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d1) := r in let '(od, rcv) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
        /\ frm0 fc' /\ -2^31 <= rcv < 2^31
        /\ dinv d1 /\ mf ZD_TICKS_S dg d1
        /\ presS F (winVS F) m m'
        /\ rw_cells psegsS m' RERRNO [C4 errv]                                                                          
        /\ rw_cells psegsS m' sp frame
        /\ (forall A0 cs, rw_cells psegsS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
              rw_cells psegsS m' A0 cs)
        /\ match od with
           | Some dd => rcv = Z_OK
                        /\ exists (P : mem -> DS -> list Z -> list block -> list block -> Prop),
                             pend_lawsS zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp P K_DEF (ZO_def z dd) pd hnv
                             /\ MemInvSc P hp F d1 st' m' cg
           | None => rcv <> Z_OK /\ MemInvSc librep hp F d1 st' m' cg
           end.

                                                                                                                          
                                                                                                                                         
                                                         
  Definition dcopy_call_siteS_stmt : Prop :=
    forall (F : actxS) (sp : Z) (frame : list cell) (d : DS) (st0 st : PState) (m0 m : mem) (c : vmc) (LA LBL : list block)
           (errv : word) (p : bptr) (A pv hnv : Z) (slot : N) (z : zstrm) (ds : deflate_state)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F ->
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME -> ac_lo F + DCOPY_DEPTH_S <= sp ->
      zinl_grantP librep hp F d st0 c LA LBL m0 sp 112 st m errv p A ->
                                                                                                       
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) -> TrampSysStmtS.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsS m ->
      stk psegsS m (ac_lo F) (ac_sp F) -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.astr_okS m) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
      ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZD_TICKS_S < 2^31 ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) (zgrant d p (16 + 112))) st
        (dcopy_postS F sp frame (zgrant d p (16 + 112)) m (zgrow_c c A (16 + 112)) z hnv (A + 16) errv
                     x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (A + 16)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATECOPY_S) fc None m (seg_rom psegsS)).
End DcopyCallSiteS.
