(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.                     
Import -(notations) DslZlibS.                                                                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).                            

Definition P_INFLATE_S : Z := AddrPS.f_inflate.                                                   
 
Definition ZIF_TICKS_S : Z := 2.                                                                  
 
Definition INFL_DEPTH_S : Z := 16384.                                                             



Definition hd_put_sync_dS (id : Z) (h : gz_header) (d : DS) : DS :=                               
  if id =? 0 then d
  else let t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h) in
       sd_t d (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h))).

Section InflateSiteS.                                                                             
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.                                               
  

  Variable srep_inf : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : (word -> option byte) -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.

  Definition inflate_sitePS_stmt : Prop :=                                                        
    forall (F : actxS) (sp : Z) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z)    
           (z : zstrm) (ist : inflate_state) (inp outp out_cap flush : Z) (inb : list Z) (frame : list cell)      
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      LR_SLOT_INF_lawS librep srep_inf trep tfp hfp ->    
      LR_BLKS_lawS librep -> LR_ZTINV_lawS librep ->      
      LR_HP_SOME_lawS hp -> LR_HP_NZ_lawS hp ->            
      LR_ZSTRM_lawS librep ->                              
      sactx_ok F -> MemInvSc librep hp F d st m c -> dinv d ->                                   
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->    
      sp <= ac_sp F - S_DS_FRAME ->    
      ac_lo F + INFL_DEPTH_S <= sp ->                                                             
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegsS m (PDSL_STATICS + 8) [C8 (wz inp)] ->                                       
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->    
      rw_cells psegsS m (PDSL_STATICS + 16) [C8 (wz outp)] -> 0 <= outp < 2^64 ->                 
      0 <= out_cap <= 16384 ->
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__next_in) [C8 (wz inp)] ->      
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_in) [C4 (wz (zlength inb))] ->    
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__next_out) [C8 (wz outp)] ->    
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_out) [C4 (wz out_cap)] ->    
      Z_NO_FLUSH <= flush <= Z_TREES ->
      d_alloc_n d + ZIF_TICKS_S < 2^31 ->                                                         
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0                                          
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush
                                  (hd_lookup (zt_heads (d_t d)) (is_head ist))) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte)
                  (nb : list (N * (bptr * Z))) (junk' : list byte),
             ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7    
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)    
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZIF_TICKS_S                           
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ MemInvSc librep hp F                                                               
                  (let d2 := hd_put_sync_dS (is_head ist) hd' d' in                                
                   sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st' m' c
             /\ rw_cells psegsS m' sp frame      
             /\ presS F (winVS F) m m'           
             /\ rw_cells psegsS m' (PDSL_STATICS + 16) [C8 (wz outp)]    
             /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__next_in) [C8 (wz (inp + zr_consumed zr))]    
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_in) [C4 (wz (zlength inb - zr_consumed zr))]    
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__next_out) [C8 (wz (outp + zlength (zr_output zr)))]    
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_out) [C4 (wz (out_cap - zlength (zr_output zr)))]    
             /\ rw_cells psegsS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));        
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz flush) x12    
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATE_S) fc None m (seg_rom psegsS)).                                       
End InflateSiteS.
