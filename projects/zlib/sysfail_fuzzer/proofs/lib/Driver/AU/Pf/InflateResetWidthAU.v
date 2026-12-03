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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wdsegA.
Section Width.
Context {rc:runConstT}. Variables (FR:bvmap 5 word) (fc:bv 32).
Lemma window (Q:machine_state->Prop)(R:footprint)(base mode pv:Z)(m:mem)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=base<256 -> 0<=mode<256 ->
 let wb:=SA_A15_lib.nwbSA base mode in
 (forall a2 nwb:word, nwb=wz wb -> evtF psegsAUS R Q (MS (mkR (wz IR2) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) nwb a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 nwb x25 x26 x27 x28 x29 x30 x31)
 FR (wz AddrAUS.f_inflateReset2) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz mode) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 (wz (base mod 8)) x25 x26 x27 x28 x29 x30 x31)
 FR (wz MODE) fc None m (seg_rom psegsAUS)).
Proof.
 intros base_bound mode_bound wb next. unfold MODE,IR2 in *. do 9 zstep.
 match goal with |- context [Z.land ?e 255] =>
   replace (Z.land e 255) with (mode mod 5)
   by (clear -mode_bound; ASegKitA.byte_eq20 mode mode_bound) end.
 assert (cases: mode mod 5=0 \/ mode mod 5=1 \/ mode mod 5=2 \/ mode mod 5=3 \/ mode mod 5=4) by (pose proof (Z.mod_pos_bound mode 5 ltac:(lia));lia).
 destruct cases as [c0|[c1|[c2|[c3|c4]]]];rewrite ?c0,?c1,?c2,?c3,?c4.
 all:unfold wb,SA_A15_lib.nwbSA in next;rewrite ?c0,?c1,?c2,?c3,?c4 in next.
 - zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;do 3 zstep;eapply next;clear -base_bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base base_bound.
 - zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;do 5 zstep;eapply next;clear -base_bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base base_bound.
 - zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;do 4 zstep;eapply next;clear -base_bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base base_bound.
 - zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;do 5 zstep;eapply next;clear -base_bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base base_bound.
 - zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;zstep;zstep;A_wdsegA.brlit;do 5 zstep;eapply next;clear -base_bound;apply bv_eq;rewrite !Z_to_bv_unsigned;ASegKitA.byte_eq20 base base_bound.
Qed.
End Width.
