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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsS.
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

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvS librep hp).

   
   
   
   
  Definition frag_L0x_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS)
           (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> dconstS K d -> d_step_max d <= d_budget d ->
      evt psegsS
        (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 x8 (wz 1) (wz (d_step_max d)) (wz (d_budget d)) x13 x14 x15 x16 x17 x20 x25 x26
                                     x28 x29 x30 x31)
                             FR (wz S_UNREACHED) fc None m (seg_rom psegsS))
        (MS (lregsS F x1 x5 x6 x7 x8 (wz 1) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_LOOP_HEAD) fc None m
            (seg_rom psegsS)).

   
  Definition frag_L0_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS)
           (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> dconstS K d -> loop_live d = true -> vroom d ->
      let '(raw, d2) := l0_d d in
      evt psegsS
        (fun ms' => exists (y12 y13 y14 y15 y16 y17 : word) (m' : mem),
             ms' = MS (lregsS F (wz (addr! (AddrPS.f_target_run + 0x3a8))) x5 x6 x7 x8 (wz raw) (wz (d_budget d + 1))
                              y12 y13 y14 y15 y16 y17 x20 x25 x26 x28 x29 x30 x31)
                      FR (wz (if raw =? 255 then S_VOP_HEAD else S_DISPATCH)) fc None m' (seg_rom psegsS)
             /\ 0 <= raw < 256 /\ MINV F d2 st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m')
        (MS (lregsS F x1 x5 x6 x7 x8 (wz 1) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_LOOP_HEAD) fc None m
            (seg_rom psegsS)).
End FragsS.
