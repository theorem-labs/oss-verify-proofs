(*                           SITE                (          , R3; owner       ) = UBSan (DU) twin of                             (        ), module ...D17b.DU.Tr2.Sites.KILL_INF_r2: the same text over         (DUImg, DU RMalloc*,        PSpFrame + ArmStmtP: kill_stmtP at DU P_INFLATE_END = AddrU.f_inflateEnd). *)
(*                           SITE KILL_INF_r2 (       R3, R7; owner       ), from 11-15 w2 D17b/DP/Sp/P_end.v l.113 (Hypothesis
   KILL_INF: the inflateEnd destructor at ZArmsD's concrete model zkillD_infP, over the free librep / hp), carried to r2: the
   only change is the vocabulary, D17b/DP/Tr2/ArmStmtP.kill_stmtP (r2 frame) instead of D17b/DslSpec/ArmStmtP.kill_stmtP.
   P_INFLATE_END is Tr2/ArmStmtP's (AddrP.f_inflateEnd, dsl_hclear's kind-4 tail jump). Not the record field am_kill_inf
   (that one is over the free zkill_inf;     names it AM_KILL_INF). Use as a Section Hypothesis named
   KILL_INF : KILL_INF_r2_stmt librep hp   (the 11-15 name, R1). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST: zkillD_infP *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section KillInfR2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition KILL_INF_r2_stmt : Prop :=
    forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP librep hp P_INFLATE_END (zkillD_infP z st) pv F i d.
End KillInfR2.
