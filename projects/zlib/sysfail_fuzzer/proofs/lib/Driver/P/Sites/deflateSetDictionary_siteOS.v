(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_setdict14_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.    
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.                           
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).    

Definition P_DEFLATESETDICTIONARY_S : Z := AddrPS.f_deflateSetDictionary.                        


Definition DSD_DEPTH_S : Z := 16384.                                                              

Section DSetDictSiteS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.                                             

   
  Definition dsetdict_postOS (F : actxS) (sp : Z) (d : DS) (st : PState) (m : word -> option byte) (c : vmc)    
      (frame : list cell) (slot : N) (hnv : Z) (ds' : deflate_state) (zr : ZRet)                                  
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7    
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvSc librep hp F                                                                     
           (sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) st m' c
      /\ rw_cells psegsS m' sp frame      
      /\ presS F (winVS F) m m'           
      /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__adler) [C8 (wz (zs_adler (zr_strm zr)))]    
      /\ 0 <= zs_adler (zr_strm zr) < 2^64.

  Definition deflateSetDictionary_siteOS_body : Prop :=
    forall (F : actxS) (sp : Z) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z)    
           (z : zstrm) (ds : deflate_state) (dp : Z) (dc : list Z) (frame : list cell)                 
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      

      sactx_ok F -> MemInvSc librep hp F d st m c ->
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME ->    
      ac_lo F + DSD_DEPTH_S <= sp ->
      dinv d ->
      BlkDef.dblk d ->    
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      rw_cells psegsS m (PDSL_STATICS + 24) [C8 (wz dp)] ->                                       
      bytes_at psegsS m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc <= 32768 ->    
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegsS                                                                                  
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc in
           dsetdict_postOS F sp d st m c frame slot hnv ds' zr x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ms')   
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz dp) (wz (zlength dc))    
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_DEFLATESETDICTIONARY_S) fc None m (seg_rom psegsS)).                          
End DSetDictSiteS.

 
Definition SREP_DEF_ADLER_S
    (srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop) : Prop :=
  forall m L HA pv z ds, srep_def m L HA pv z ds ->
    rw_cells psegsS m (pv + AddrPS.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))] /\ 0 <= zs_adler z < 2^64.
Definition SREP_DEF_RDI_S
    (srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop) : Prop :=
  forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.

 
Definition deflateSetDictionary_siteOS_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop)
         (hp : option DslZlibS.zobj -> Z -> Prop)
         (srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop)
         (trep : (word -> option byte) -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop),
    LR_SLOT_DEF_lawS librep srep_def -> LR_BLKS_lawS librep -> LR_ZTINV_lawS librep ->
    LR_HP_SOME_lawS hp -> LR_HP_NZ_lawS hp -> LR_ZSTRM_lawS librep ->
    ZdStmt2DP.zd_lib2DP srep_def trep -> SREP_DEF_ADLER_S srep_def -> SREP_DEF_RDI_S srep_def ->
    blk_setdict14_r2.blk_setdict14_r2_stmt ->
    deflateSetDictionary_siteOS_body librep hp.
