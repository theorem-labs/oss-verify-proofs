(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
Import ListNotations. Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_walk.
Lemma entry {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) :
  evtF psegsAUS RNG Q (MS (mkR (wz SA37_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz 5) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz SA37_ENTRY) fc None m (seg_rom psegsAUS)).
Proof.
  intro K. unfold SA37_ENTRY, SA37_RET_HGET in *. do 4 zstep. exact K.
Qed.

Lemma read {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) :
  evtF psegsAUS RNG Q (MS (mkR (wz SA37_RET_BYTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz SA37_RET_HGET) fc None m (seg_rom psegsAUS)).
Proof.
  intro K. unfold SA37_RET_HGET, SA37_RET_BYTE in *. do 3 zstep. exact K.
Qed.

Lemma finish {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (rv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
  -2^31<=rv<2^31 ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if rv =? 0 then 0 else 1)) x22 (wz rv) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz rv) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_RET_NOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros R K. unfold SA37_RET_NOTE, SAU_DEPI in *. do 3 zstep. first [rewrite (SA_A37_walk.snez_rc37A rv R)|rewrite (SA_A37_walk.snez_rc37B rv R)]. exact K.
Qed.

Lemma entry_address : SAU_ARM_ENTRY 37 = SA37_ENTRY.
Proof. reflexivity. Qed.
