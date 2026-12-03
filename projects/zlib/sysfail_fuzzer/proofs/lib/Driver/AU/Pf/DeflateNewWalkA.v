(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).


Lemma default_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz (8)) (wz (15)) (wz (8)) (wz (0)) x12 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_deflateInit2_)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_deflateInit_)) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 7 zstep. exact k.
Qed.

Lemma first_byte {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x1554))) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x154c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma second_byte {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x1564))) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz (171)) x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1558))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma third_byte {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x1570))) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1564))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma fourth_byte {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x1580))) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x27 x25 x26 x10 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1570))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 4 zstep. exact k.
Qed.

Lemma last_byte {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x1594))) x2 x3 x4 x5 x6 x7 x8 x9 x24 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x158c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma flag {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x2fd4))) x2 x3 x4 x5 x6 x7 x8 x9 x23 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_flag)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fcc))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma allocate {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x2fe0))) x2 x3 x4 x5 x6 x7 x8 x9 x23 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_new_stream)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fd8))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma allocation_refused {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c1c))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fe0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. zstep. brF_t B0. exact k.
Qed.

Lemma allocation_granted {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (pv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<pv<2^64 ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz (pv)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fe8))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fe0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros H0 k. zstep. brF_f B0. zstep. exact k.
Qed.

Lemma simple_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3088))) x2 x3 x4 x5 x6 x7 x8 x9 x23 x21 (wz (0x22700)) (wz (112)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_deflateInit_)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x306c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. zstep. brF_f B0. do 6 zstep. exact k.
Qed.

Lemma custom_init {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3284))) x2 x3 x4 x5 x6 x7 x8 x9 x23 x21 (wz (8)) x22 x25 x26 (wz (0x22700)) (wz (112)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_deflateInit2_)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x306c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. zstep. brF_t B0. do 10 zstep. exact k.
Qed.

Lemma simple_initialized {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (15)) x23 x24 x25 x26 x10 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3288))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3088))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma custom_initialized {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x10 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3288))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3284))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 1 zstep. exact k.
Qed.

Lemma describe_format {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (0x2254c)) (wz (0x22720)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3290))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3288))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma describe_arguments {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x24 x11 x21 x22 x25 x26 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32a8))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3294))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 5 zstep. exact k.
Qed.

Lemma describe {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x32b4))) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x27 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_note)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32ac))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 2 zstep. exact k.
Qed.

Lemma describe_error {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (rcv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
  -2^31<=rcv<2^31 -> rcv<>0 ->
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3498))) x2 x3 x4 x5 x6 x7 x8 x9 x24 x23 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (rcv)) x28 x29 x30 x31) FR (wz (AddrAUS.f_note_msg)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz (rcv)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32b4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros H0 H1 k. zstep. brF_f B0. do 4 zstep. exact k.
Qed.

Lemma file_stream {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (wb:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3c18))) x2 x3 x4 x5 x6 x7 x8 x9 x24 (wz (3)) x23 (wz (wb+64)) x14 x15 x16 x17 x18 x19 x20 x21 (wz (wb)) x23 x24 x25 x26 (wz (0)) x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_hput)) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (wb)) x23 x24 x25 x26 (wz (0)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32b4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. zstep. brF_t B0. do 6 zstep. exact k.
Qed.

Lemma error_return {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c1c))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3498))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 3 zstep. exact k.
Qed.

Lemma filed {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c1c))) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c18))) fc None m (seg_rom psegsAUS)).
Proof.
  intros  k. do 1 zstep. exact k.
Qed.
