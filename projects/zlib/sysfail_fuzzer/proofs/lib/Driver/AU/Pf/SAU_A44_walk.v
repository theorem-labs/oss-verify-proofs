(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_pc SAU_A44_flag SAU_A44_local SAU_A44_tail.

Lemma sa44_entry_arm : SAU_ARM_ENTRY 44%N = SA44_ENTRY.
Proof. reflexivity. Qed.

Section Entry.
  Context {rc : runConstT}.
   
  Lemma sa44_hget : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA44_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 5) (wz 0) x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz SA44_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA44_RET_HGET, SA44_ENTRY in *.
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa44_stage : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA44_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz SA44_SCIO) (wz (2^15)) (wz 1) x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz SA44_RET_HGET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA44_RET_STAGE, SA44_RET_HGET, SA44_SCIO in *.
    do 7 zstep. exact K.
  Qed.

   
  Lemma sa44_flag_call : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA44_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (wz SA44_RET_STAGE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA44_RET_FLAG, SA44_RET_STAGE in *.
    do 3 zstep. exact K.
  Qed.
End Entry.
