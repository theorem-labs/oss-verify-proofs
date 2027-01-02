(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame ArmStmtS.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zalloc_siteAS dsl_zalloc_spec_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMalloc_iface.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition S_NEW_STREAM : Z := AddrPS.f_new_stream.
 
Definition NEW_STREAM_DEPTH_S : Z := 16 + P_ZALLOC_STACK.




Section NewStreamSiteS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Definition new_streamS_post (F : actxS) (d : DS) (st : PState) (c : vmc) (m : mem) (sp : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegsS)
      /\ ps_so st' = ps_so st
      /\ (forall A0 cs, rw_cells psegsS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF -> rw_cells psegsS m' A0 cs)
      /\ presS F (winVS F) m m'
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ MemInvSc librep hp F d st' m' c
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + 112) /\ a0 = wz (A + 16) /\ rblock_range A (16 + 112) /\ d_live d + (16 + 112) <= 4194304
             /\ MemInvSc (librepG librep) hp F d' st' m' (zgrow_c c A (16 + 112))
             /\ rw_cells psegsS m' (A + 16) ZdStmtDP.fresh_zstream_cells
         end.

   
  Definition new_stream_siteS_stmt : Prop :=
    zalloc_siteAS_stmt librep hp ->
    forall (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc) (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvSc librep hp F d st m c -> dinv d ->
    rw_cells psegsS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->      
    ac_lo F + NEW_STREAM_DEPTH_S <= sp -> sp <= ac_sp F - S_DS_FRAME -> sp mod 16 = 0 ->    
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegsS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream d) st
          (new_streamS_post F d st c m sp x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz S_NEW_STREAM) fc None m (seg_rom psegsS)).
End NewStreamSiteS.
