(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdHd5p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdName3p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdXsimp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdExl4p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdOs3p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdTm2p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdFl3p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section HdArms.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.
  Hypothesis MEMCPY : memcpy_run6p.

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
