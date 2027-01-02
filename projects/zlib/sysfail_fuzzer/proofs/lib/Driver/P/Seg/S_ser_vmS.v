(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section SerVmS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp     : option DslZlibS.zobj -> Z -> Prop.

   
  Definition ser_vm_stmtS (kind : Z) (streamf : DS -> DslZlibS.zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS) (c : vmc)
           (i : N) (o : DslZlibS.zobj) (n : Z) (stream : list Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MemInvSc librep hp F d st m c -> sprivS F s sv m -> dinv d -> PS_cells0S m F ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      (ra = wz S_SER_RA_SNAP \/ ra = wz S_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (ac_sp F + S_S_OFF) -> frm0 fc ->
      evt psegsS (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                    ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
                    /\ frm0 fc' /\ MemInvS librep hp F d st m' /\ PS_cellsNS m' F stream /\ sprivS F s sv m' /\ presS F (winSpS F) m m')
        (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).

   
  Definition ser_vm_of_stmt : Prop :=
    forall kind streamf, ser_stmtS librep hp kind streamf -> ser_vm_stmtS kind streamf.
End SerVmS.
