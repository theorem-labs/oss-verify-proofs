(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
   
   
   
  Definition frag_L0x_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> dconstSU K d -> d_step_max d <= d_budget d ->
      evt psegsUS
        (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 (wz (d_step_max d)) (wz (d_budget d)) x12 x13 x14 x15 x16 x17 x20 x25 x27
                                      x28 x29 x30 x31)
                             FR (wz SU_UNREACHED) fc None m (seg_rom psegsUS))
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_LOOP_HEAD) fc None m
            (seg_rom psegsUS)).

   
  Definition frag_L0_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> dconstSU K d -> loop_live d = true -> vroom d ->
      let '(raw, d2) := l0_d d in
      evt psegsUS
        (fun ms' => exists (y12 y13 y14 y15 y16 y17 : word) (m' : mem),
             ms' = MS (lregsSU F rep (wz (addr! (AddrUS.f_target_run + 0x250))) x5 x6 x7 (wz raw) (wz (d_budget d + 1))
                               y12 y13 y14 y15 y16 y17 x20 x25 x27 x28 x29 x30 x31)
                      FR (wz (if raw =? 255 then SU_VOP_HEAD else SU_DISPATCH)) fc None m' (seg_rom psegsUS)
             /\ 0 <= raw < 256 /\ MINV F d2 st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m')
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_LOOP_HEAD) fc None m
            (seg_rom psegsUS)).
End FragsSU.
