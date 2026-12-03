(*                          (claim                        ;                        , route K,                         ): the
   DU twin of                                                It proves the keep site at the CONCRETE representation librepP
   (DU Tr2/LibRepP 645c3300) from the keep site at every fixed header map librepPH HA, the pattern of LibRepP.arm_stmtP_of_H.
                                         (8070b076) has librep in exactly two places: the premise "librep m d (pws c) LA LBL",
   which is opened (librepP = exists HA), and MemInvPc librep in keepO_post, which is closed by MemInvPc_closeH. So the generic
   DU keep proof (du/keep_siteO_stmt_r2_proof e4a3354f = A_keepO.keep_siteO, Hypothesis LR_FILE) is used at librepPH HA, where
   LibRepP.lrH_file holds, while the arms stay at librepP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import keep_siteO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section KeepH.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LH := (librepPH srep_def srep_inf trep tfp).

  Theorem keep_siteO_stmt_r2_of_H : (forall HA, keep_siteO_stmt_r2_stmt (LH HA) hpP) -> keep_siteO_stmt_r2_stmt LIB hpP.
  Proof.
    intros KH. unfold keep_siteO_stmt_r2_stmt.
    intros F d st m c LA LBL errv kind bs psrc bsrc x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 FR fc AOK VA VR VW PC AC SC RH LR.
    destruct LR as [HA LX].
    intros.
    eapply implM_mono; [eapply (KH HA); try eassumption; exact LX|].
    intros r st' ms' P. unfold keepO_post in P |- *.
    destruct P as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & E & F0 & MI & REST).
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', c'.
    split; [exact E|]. split; [exact F0|].
    split; [first [exact (MemInvPc_closeH srep_def srep_inf trep tfp HA _ _ _ _ _ MI) | eapply MemInvPc_closeH; exact MI]| exact REST].
  Qed.
End KeepH.

Print Assumptions keep_siteO_stmt_r2_of_H.
