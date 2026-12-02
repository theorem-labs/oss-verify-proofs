(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.                  
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEBOUND_SU : Z := AddrUS.f_deflateBound.                                        


Definition DBD_DEPTH_SU : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_STACK_U.                                                             

Section DbdSiteOSU.                                                                                
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition dbd_valSU (d : DS) (ds : deflate_state) (slen : Z) : Z :=                            
    deflateBound_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds slen.

   
  Definition dbd_postOSU (F : actxSU) (sp : Z) (d : DS) (st : PState) (m : mem) (c : vmc) (frame : list cell)    
      (ds : deflate_state) (slen : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (dbd_valSU d ds slen)) a1 a2 a3 a4 a5 a6 a7   
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegsUS)    
      /\ frm0 fc' /\ 0 <= dbd_valSU d ds slen < 2^64                                               
      /\ MemInvSUc librep hp F d st m' c                                                           
      /\ presSU F (fun _ => False) m m'                                                            
      /\ rw_cells psegsUS m' sp frame.                                                             

  

  Definition deflateBound_siteOSU_stmt : Prop :=                                                   
    forall (F : actxSU) (sp : Z) (d : DS) (st : PState) (m : mem) (c : vmc) (frame : list cell)   
           (slot : N) (z : zstrm) (ds : deflate_state) (hnv slen : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F -> MemInvSUc librep hp F d st m c ->                                            
       
      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F ->    
      sp mod 16 = 0 -> sp <= ac_sp F - SU_DS_FRAME ->                                              
      ac_lo F + DBD_DEPTH_SU <= sp ->                                                              
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      0 <= slen < 2^32 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegsUS (dbd_postOSU F sp d st m c frame ds slen FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)    
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz slen) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEBOUND_SU) fc None m (seg_rom psegsUS)).    
End DbdSiteOSU.
