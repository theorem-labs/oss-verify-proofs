(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.    
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATERESET_S : Z := AddrPS.f_deflateReset.
 
Definition DEFLATERESET_DEPTH_S : Z := ZdStmtDP.ZD_STACK_P.

Section DresetSiteOS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Definition dreset_postOS (F : actxS) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N)
      (z : zstrm) (ds : deflate_state) (hnv : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvSc librep hp F (def_slot_set d slot (zr_strm zr) ds' hnv) st m' c
      /\ dinv (def_slot_set d slot (zr_strm zr) ds' hnv)
      /\ rw_cells psegsS m' sp frame
      /\ presS F (winVS F) m m'.

  

  Definition deflateReset_siteOS_body : Prop :=
    forall (F : actxS) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm)
           (ds : deflate_state) (hnv : Z)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME ->
      ac_lo F + DEFLATERESET_DEPTH_S <= sp ->
      dinv d ->
      BlkDef.dblk d ->    
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegsS (dreset_postOS F sp frame d st m c slot z ds hnv FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATERESET_S) fc None m (seg_rom psegsS)).
End DresetSiteOS.



Definition deflateReset_siteOS_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop)
         (srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop)
         (trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop),    
    LR_FRAME_lawS librep -> LR_SLOT_DEF_lawS librep srep_def -> LR_BLKS_lawS librep -> LR_ZTINV_lawS librep ->
    LR_HP_SOME_lawS hp -> LR_HP_NZ_lawS hp ->
    LR_ZSTRM_lawS librep ->    
    ZdStmt2DP.zd_lib2DP srep_def trep ->    
    deflateReset_siteOS_body librep hp.
