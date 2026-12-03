(*                           SITE                (          , R3; owner       ) = UBSan (DU) twin of                             (        ), module ...D17b.DU.Tr2.Sites.KILL_DEF_r2: the same text over         (DUImg, DU RMalloc*,        PSpFrame + ArmStmtP: kill_stmtP at DU P_DEFLATE_END = AddrU.f_deflateEnd). *)
(*                           SITE KILL_DEF_r2 (       R3, R7; owner       ), from 11-15 w2 D17b/DP/Sp/P_end.v l.111 (Hypothesis
   KILL_DEF: the deflateEnd destructor at ZArmsD's concrete model zkillD_defP, over the free librep / hp), carried to r2: the
   only change is the vocabulary, D17b/DP/Tr2/ArmStmtP.kill_stmtP (r2 frame) instead of D17b/DslSpec/ArmStmtP.kill_stmtP.
   P_DEFLATE_END is Tr2/ArmStmtP's (AddrP.f_deflateEnd, dsl_hclear's kind-3 tail jump). Not the record field am_kill_def
   (that one is over the free zkill_def;     names it AM_KILL_DEF). Use as a Section Hypothesis named
   KILL_DEF : KILL_DEF_r2_stmt librep hp   (the 11-15 name, R1). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST: zkillD_defP *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section KillDefR2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition KILL_DEF_r2_stmt : Prop :=
    forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP librep hp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
End KillDefR2.
