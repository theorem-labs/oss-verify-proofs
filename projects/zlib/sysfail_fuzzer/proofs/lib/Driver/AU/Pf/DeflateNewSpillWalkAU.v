(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Mem Cells InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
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



Lemma save_level {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (sp+72) 8 -> rng R (sp+72) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1558))) fc None (write_to_mem m (wa (sp+72)) (le8 x10)) (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1554))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. pose proof (wr_at_store_ok psegsAUS m (sp+72) 8 0 8 cells ltac:(lia) ltac:(lia)) as can. rewrite Z.add_0_r in can. zstep. exact done.
Qed.

Lemma save_vm {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (sp+88) 8 -> rng R (sp+88) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x158c))) fc None (write_to_mem m (wa (sp+88)) (le8 x24)) (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1588))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. pose proof (wr_at_store_ok psegsAUS m (sp+88) 8 0 8 cells ltac:(lia) ltac:(lia)) as can. rewrite Z.add_0_r in can. zstep. exact done.
Qed.

Lemma save_flag {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (sp+80) 8 -> rng R (sp+80) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fd8))) fc None (write_to_mem m (wa (sp+80)) (le8 x10)) (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fd4))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. pose proof (wr_at_store_ok psegsAUS m (sp+80) 8 0 8 cells ltac:(lia) ltac:(lia)) as can. rewrite Z.add_0_r in can. zstep. exact done.
Qed.

Lemma read_vm {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z) (v:word)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+88) [C8 v] -> rng R (sp+88) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 v x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fcc))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fc8))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. zstep. exact done.
Qed.

Lemma read_level {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z) (v:word)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+72) [C8 v] -> rng R (sp+72) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 v x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2ff4))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2ff0))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. zstep. exact done.
Qed.

Lemma read_flag {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z) (v:word)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+80) [C8 v] -> rng R (sp+80) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) v x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x306c))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3068))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. zstep. exact done.
Qed.

Lemma restore_vm {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z) (v:word)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+88) [C8 v] -> rng R (sp+88) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 v x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3294))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3290))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. zstep. exact done.
Qed.

Lemma restore_flag {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (sp:Z) (v:word)
 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+80) [C8 v] -> rng R (sp+80) 8 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 v x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32ac))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (sp)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x32a8))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low align mi cells inside done. zstep. exact done.
Qed.
