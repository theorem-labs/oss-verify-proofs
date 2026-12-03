(* E13 remainder (          ): the header arms at cv_hd v <> 0, closed. EXTRA's core discharges the EXTRAh of EXLEN and OS,
   OS's core from + 0x12ec discharges the OS0h of TIME and FLAGS; what is left is the callees' run facts (ROM, CRC, CRCN,
   MEMCPY), as for every other arm. HEAD, EXTRA's walk:          's hd1 / ext1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 IS6h InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6 Callee6c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHdHd5 InflHdHcrc InflHdCom3 InflHdName3 InflHdXsim InflHdExl4
  InflHdOs3 InflHdTm2 InflHdFl3.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HdArms.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.
  Hypothesis CRCN : crc32_null_run6j ROM.
  Hypothesis MEMCPY : memcpy_run6u.

  Theorem harm_HEAD_ok : harm_stmt HEAD.
  Proof. eapply harm_HEAD_sim; first [exact ROMok | exact CRC | exact CRCN]. Qed.

  Theorem harm_HCRC_ok : harm_stmt HCRC.
  Proof. exact (harm_HCRC_sim ROM ROMok CRCN). Qed.

  Theorem harm_COMMENT_ok : harm_stmt COMMENT.
  Proof. eapply harm_COMMENT_sim; first [exact ROMok | exact CRC | exact CRCN]. Qed.

  Theorem harm_NAME_ok : harm_stmt NAME.
  Proof. eapply harm_NAME_sim; first [exact ROMok | exact CRC | exact CRCN]. Qed.

  Theorem harm_EXTRA_ok : harm_stmt EXTRA.
  Proof. exact (harm_EXTRA_sim ROM ROMok CRC CRCN MEMCPY). Qed.

  Theorem harm_EXLEN_ok : harm_stmt EXLEN.
  Proof. exact (harm_EXLEN_sim ROM ROMok CRC (extra_core_h ROM ROMok CRC CRCN MEMCPY)). Qed.

  Theorem harm_OS_ok : harm_stmt OS.
  Proof. exact (harm_OS_sim ROM ROMok CRC (extra_core_h ROM ROMok CRC CRCN MEMCPY)). Qed.

  Theorem harm_TIME_ok : harm_stmt TIME.
  Proof. exact (harm_TIME_sim ROM ROMok CRC (os_core0_h ROM ROMok CRC (extra_core_h ROM ROMok CRC CRCN MEMCPY))). Qed.

  Theorem harm_FLAGS_ok : harm_stmt FLAGS.
  Proof. exact (harm_FLAGS_sim ROM ROMok CRC (os_core0_h ROM ROMok CRC (extra_core_h ROM ROMok CRC CRCN MEMCPY))). Qed.
End HdArms.
End FXG.
