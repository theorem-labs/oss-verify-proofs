(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk SA_A15_walk SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import InflateNewLabelsA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wdsegA.
Section Width.
Context {rc:runConstT}. Variables (fr:bvmap 5 word)(fc:bv 32)(m:mem)(R:footprint)(Q:machine_state->Prop).
Local Ltac to_new :=
 lazymatch goal with |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
  tryif unify pc (wz AddrAS.f_new_stream) then idtac else (zstep;try A_wdsegA.brlit;to_new) end.
Lemma window (V bit base mode:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x25 x26 x27 x28 x29 x30 x31:word):
 0<=base<256 ->
 (forall y11 y12 nw:word, nw=wz(SA_A15_lib.nwbSA base mode) -> evtF psegsAS R Q (MS (mkR (wz (NEW)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) y11 y12 x13 x14 x15 x16 x17 x18 x19 (wz (V)) x21 (wz (bit)) nw (wz (base mod 8)) x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAS.f_new_stream) fc None m (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (bit)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (V)) x21 x22 (wz (mode mod 5)) (wz (base mod 8)) x25 x26 x27 x28 x29 x30 x31) fr (wz FLAG) fc None m (seg_rom psegsAS)).
Proof.
 intros bound next;unfold FLAG,FLAG_EMPTY,NEW,SA_A15_lib.nwbSA in *.
 assert (cases:mode mod 5=0 \/ mode mod 5=1 \/ mode mod 5=2 \/ mode mod 5=3 \/ mode mod 5=4) by (pose proof (Z.mod_pos_bound mode 5 ltac:(lia));lia).
 destruct cases as [c|[c|[c|[c|c]]]];rewrite c in *.
 all:to_new;eapply next;clear -bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base bound.
Qed.
Lemma empty (V bit base:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31:word):
 0<=base<256 ->
 (forall y11 y12 nw:word, nw=wz(SA_A15_lib.nwbSA base 0) -> evtF psegsAS R Q (MS (mkR (wz (NEW)) x2 x3 x4 x5 x6 x7 x8 x9 (wz (V)) y11 y12 x13 x14 x15 x16 x17 x18 x19 (wz (V)) x21 (wz (bit)) nw (wz (base mod 8)) x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAS.f_new_stream) fc None m (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (bit)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (V)) x21 x22 x23 (wz (base mod 8)) x25 x26 x27 x28 x29 x30 x31) fr (wz FLAG_EMPTY) fc None m (seg_rom psegsAS)).
Proof.
 intros bound next;unfold FLAG,FLAG_EMPTY,NEW,SA_A15_lib.nwbSA in *.
 do 4 zstep;eapply next;clear -bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base bound.
Qed.
End Width.
