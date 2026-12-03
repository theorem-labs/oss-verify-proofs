(*                                  LIBREP THEME FILE LibRepBud_r2, PLAIN (DP) (           ,    ,    ; the lead's word of
         ; owner of the proof:       ). ONE field:
     LR_PSD : forall F d s m, MemInvP librep hp F d s m -> PSd d
   the budget lift's stream-fact premise (the arm_stmtPxB_of MPS argument) for the arms whose 11-15 budget fact takes
   BudKeepC.PSd (arms 4 params, 10 push, 13 reset: D17b/DslSpec/BudConc.v bud_keep_push l.107 and the params / reset theorems
   beside it). 11-15                                 l.68 MPS_P (and its UBSan twin                         MPS_U), carried to
   the FREE librep of D17b/DP/Tr2/ArmStmtP. PSd and Pdef are D17b/DslSpec/BudKeepC's (l.37, l.170), imported, not copied (   ).
   The text is the DU twin                         with only the vocabulary roots changed (         's              ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepBud_r2.
   Use as a Section Hypothesis named LR_PSD : LR_PSD_stmt librep hp (             section 3).
   STATUS         published by the     's word (    ) BEFORE it could be compiled: its one import D17b/DslSpec/BudKeepC (PSd) is not yet built in       (       places BudKeepB/C now).           compiles it the moment BudKeepC is built and republishes only if that build fails. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd, Pdef: image free (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section LibRepBud.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** MPS_U at the relation: every def slot of a represented D-state carries BudKeepC.Pdef (BudKeepC.PSd) *)
  Definition LR_PSD_stmt : Prop :=
    forall (F : actxP) (d : DS) (s : PState) (m : word -> option byte),
      MemInvP librep hp F d s m -> BudKeepC.PSd d.
End LibRepBud.
