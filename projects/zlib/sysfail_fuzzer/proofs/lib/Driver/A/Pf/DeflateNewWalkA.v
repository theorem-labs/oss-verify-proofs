(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).


Lemma default_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz (8)) (wz (15)) (wz (8)) (wz (0)) x12 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_deflateInit2_)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_deflateInit_)) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 7 zstep. exact k.
Qed.

Lemma flag_return {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3824))) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x10 x28 x29 x30 x31) FR (wz (AddrAS.f_new_stream)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3818))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma allocation_refused {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x5090))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3824))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. zstep. brF_f B0. zstep. exact k.
Qed.

Lemma allocation_granted {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (pv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<pv<2^64 ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz (pv)) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3830))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3824))) fc None m (seg_rom psegsAS)).
Proof.
  intros H0 k. zstep. brF_t B0. zstep. exact k.
Qed.

Lemma simple_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x384c))) x2 x3 x4 x5 x6 x7 x8 x9 x25 x22 (wz (0x226c0)) (wz (112)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (1)) x28 x29 x30 x31) FR (wz (AddrAS.f_deflateInit_)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (1)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3830))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. zstep. brF_f B0. do 6 zstep. exact k.
Qed.

Lemma custom_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3cc0))) x2 x3 x4 x5 x6 x7 x8 x9 x25 x22 (wz (8)) x26 x23 x24 (wz (0x226c0)) (wz (112)) x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (0)) x28 x29 x30 x31) FR (wz (AddrAS.f_deflateInit2_)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (0)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3830))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. zstep. brF_t B0. do 10 zstep. exact k.
Qed.

Lemma simple_initialized {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x10 x22 x23 x24 x25 (wz (15)) x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cc4))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x384c))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma custom_initialized {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cc4))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cc0))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 1 zstep. exact k.
Qed.

Lemma describe {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3cec))) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz (0x226e0)) x22 x26 x23 x24 x27 x21 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_note)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cc4))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 10 zstep. exact k.
Qed.

Lemma describe_error {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (rcv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  -2^31<=rcv<2^31 -> rcv<>0 ->
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3cfc))) x2 x3 x4 x5 x6 x7 x8 x9 x20 x25 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (rcv)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_note_msg)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (rcv)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cec))) fc None m (seg_rom psegsAS)).
Proof.
  intros H0 H1 k. zstep. brF_f B0. do 3 zstep. exact k.
Qed.

Lemma file_stream {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (wb:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3d14))) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz (3)) x25 (wz (wb+64)) x14 x15 x16 x17 x18 x19 x20 (wz (0)) x22 x23 x24 x25 (wz (wb)) x27 x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_hput)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (0)) x22 x23 x24 x25 (wz (wb)) x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cec))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. zstep. brF_t B0. do 5 zstep. exact k.
Qed.

Lemma error_return {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x5090))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3cfc))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma filed {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x5090))) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3d14))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 1 zstep. exact k.
Qed.

Lemma flag {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step+0x3818))) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_flag)) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3810))) fc None m (seg_rom psegsAS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.
