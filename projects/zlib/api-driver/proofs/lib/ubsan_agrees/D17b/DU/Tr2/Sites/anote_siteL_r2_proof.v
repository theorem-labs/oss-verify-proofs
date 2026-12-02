(*                    PROOF of the UBSan site du/anote_siteL_r2 (           's statement), RULING R3.4 /      Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.anote_siteL_r2_proof (   ). The text is       's plain proof
                                        (md5         ) with D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg: the statement's body
   is       's UBSan twin                                       over the r2 UBSan walks. *)
(*                    PROOF of the R3 site anote_siteL_r2 (                               md5                                 ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.anote_siteL_r2_proof (   ). The statement's body is the r2 lemma
   D17b/DP/Tr2/Sp/P_arm_note.anote_siteL (the note part of w2 D17b/DP/Sp/P_arm_lib.v, retargeted by       ); of the 11-15
   Section hypotheses it uses LR_FRAME, LR_VM and TW only; the site's _r2 helpers equal the library's by conversion. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_arm_note.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 anote_siteL_r2.
Open Scope Z_scope.

Theorem anote_siteL_r2_proof {rc : runConstT} : anote_siteL_r2_stmt.
Proof.
  intros zstepD zkill_def zkill_inf zser_def zser_inf librep hp LRF LRV TW.
  exact (P_arm_note.anote_siteL zstepD zkill_def zkill_inf zser_def zser_inf librep hp LRF LRV TW).
Qed.
