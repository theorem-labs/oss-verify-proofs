(*                        for        (claim                                     , sites/note_msg_siteO_r2.TAKEN): PROOF of the R3
   site note_msg_siteO_r2 (                                  md5                                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_msg_siteO_r2_proof (   ). The statement's body is the r2 lemma
   D17b/DP/Tr2/Sp/PA_notemsg.note_msg_siteO (w2 D17b/DP/Sp/PA_notemsg.v:117 retargeted by            ); the site's _r2 helpers
   (noteG_post_r2, nm_lineP_r2, P_NOTE_MSG_r2) are word-for-word copies of the library's (A_noteGO.noteG_post,
   PA_notemsg.nm_lineP, P_notemsg.P_NOTE_MSG), so the two agree by conversion. Section hypotheses of 11-15 (LR_FRAME, LR_VM,
   TW; PA_notemsg.v:80-85) are the statement's premises. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_notemsg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_msg_siteO_r2.
Open Scope Z_scope.

Theorem note_msg_siteO_r2_proof {rc : runConstT} : note_msg_siteO_r2_stmt.
Proof.
  intros librep hp LRF LRV TW. exact (PA_notemsg.note_msg_siteO librep hp LRF LRV TW).
Qed.
