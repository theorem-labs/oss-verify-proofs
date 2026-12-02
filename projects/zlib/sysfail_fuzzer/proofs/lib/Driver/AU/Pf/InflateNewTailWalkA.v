(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk SA_A15_walk SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hset.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflateNewLabelsA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Section Exit.
Context {rc:runConstT}. Variables (fr:bvmap 5 word)(fc:bv 32)(Q:machine_state->Prop)(R:footprint)(m:mem).
Lemma allocated (V pv w:Z) (plain:bool) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=pv<2^64 ->
 (pv=0 -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (2)) (wz (Z.b2z plain)) (wz (w)) x24 x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (DEPI)) fc None m (seg_rom psegsAUS))) ->
 (pv<>0 -> plain=true -> evtF psegsAUS R Q (MS (mkR (wz (PLAIN)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) (wz (I.A_ZLIB_VERSION_A)) (wz (112)) x13 x14 x15 x16 x17 x18 x19 x20 (wz (2)) (wz (Z.b2z plain)) (wz (w)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_inflateInit_)) fc None m (seg_rom psegsAUS))) ->
 (pv<>0 -> plain=false -> evtF psegsAUS R Q (MS (mkR (wz (DEEP)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) (wz (w)) (wz (I.A_ZLIB_VERSION_A)) (wz (112)) x14 x15 x16 x17 x18 x19 x20 (wz (2)) (wz (Z.b2z plain)) (wz (w)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_inflateInit2_)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (pv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (2)) (wz (Z.b2z plain)) (wz (w)) x24 x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (NEW)) fc None m (seg_rom psegsAUS)).
Proof.
 intros bound null yes no;unfold NEW,PLAIN,DEEP,DEPI in *. zstep.
 destruct (Z.eq_dec pv 0) as [->|nz].
 - brF_t B0;exact (null eq_refl).
 - brF_f B0;zstep;zstep;destruct plain.
   + brF_f B1;do 5 zstep;exact (yes nz eq_refl).
   + brF_t B1;do 6 zstep;exact (no nz eq_refl).
Qed.
Lemma plain_note (V pv w rcv:Z) (plain:bool) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x26 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR (wz (NOTE)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) (wz (FORMAT)) (wz (15)) (wz (Z.b2z plain)) (wz (rcv)) x15 x16 x17 x18 x19 x20 (wz (rcv)) (wz (Z.b2z plain)) (wz (15)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_dsl_note)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (rcv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (Z.b2z plain)) (wz (w)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (PLAIN)) fc None m (seg_rom psegsAUS)).
Proof.
 intros step;unfold PLAIN,NOTE,FORMAT in *;do 10 zstep;exact step.
Qed.
Lemma deep_note (V pv w rcv:Z) (plain:bool) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x26 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR (wz (NOTE)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) (wz (FORMAT)) (wz (w)) (wz (Z.b2z plain)) (wz (rcv)) x15 x16 x17 x18 x19 x20 (wz (rcv)) (wz (Z.b2z plain)) (wz (w)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_dsl_note)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (rcv)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (Z.b2z plain)) (wz (w)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (DEEP)) fc None m (seg_rom psegsAUS)).
Proof.
 intros step;unfold DEEP,NOTE,FORMAT in *;do 8 zstep;exact step.
Qed.
Lemma noted (V pv wb rcv:Z) (plain:bool) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x25 x26 x28 x29 x30 x31:word) :
 -2^31<=rcv<2^31 ->
 (rcv=0 -> evtF psegsAUS R Q (MS (mkR (wz (PUT)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) (wz (4)) (wz (pv)) (wz (wb+64)) x14 x15 x16 x17 x18 x19 x20 (wz (rcv)) (wz (Z.b2z plain)) (wz (wb)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_dsl_hput)) fc None m (seg_rom psegsAUS))) ->
 (rcv<>0 -> evtF psegsAUS R Q (MS (mkR (wz (MSG)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) (wz (pv)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (rcv)) (wz (Z.b2z plain)) (wz (wb)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (AddrAUS.f_note_msg)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (rcv)) (wz (Z.b2z plain)) (wz (wb)) (wz (pv)) x25 x26 (wz (V)) x28 x29 x30 x31) fr (wz (NOTE)) fc None m (seg_rom psegsAUS)).
Proof.
 intros bound put msg;unfold NOTE,MSG,PUT in *;zstep;destruct (Z.eq_dec rcv 0) as [->|nz].
 - brF_t B0;do 5 zstep;exact (put eq_refl).
 - brF_f_by B0 ltac:(first [lia|apply (SA_A13_walk.land64_nz13 rcv);[lia|exact nz|exact B0]]);do 3 zstep;exact (msg nz).
Qed.
Lemma filed (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz (DEPI)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz (PUT)) fc None m (seg_rom psegsAUS)).
Proof.
 intros next;unfold PUT,DEPI in *;zstep;exact next.
Qed.
Lemma failed (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz (DEPI)) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz (MSG)) fc None m (seg_rom psegsAUS)).
Proof.
 intros next;unfold MSG,DEPI in *;do 3 zstep;exact next.
Qed.
End Exit.
