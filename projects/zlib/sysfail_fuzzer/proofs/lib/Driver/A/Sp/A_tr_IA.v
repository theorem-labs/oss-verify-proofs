(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate A_tr_IA to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/Plain/FlKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeI6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_strlenA.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wantinfWA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).



Abbreviation checkNA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_wantinfWA.checkNA.
Abbreviation checkNA_sound := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_wantinfWA.checkNA_sound.
Abbreviation set_pc_idIA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.set_pc_idA.

 
Definition i1_vA (v : vmc) : vmc := set_pc v (u8_pc v).
Definition i0_WA (vA : Z) : list (Z * Z) := [(vA + 16, vA + 24)].

 
 
Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  image_bytes psegsAS a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegsAS M a bs.
Proof.
  intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
  - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (seg_rom psegsAS (wa a)) as [b|] eqn:E; [|discriminate].
    destruct (image_bytes psegsAS (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
    pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.



 
Lemma ro_CB_relro_namedA : forall (M : word -> option byte) a n bs,
  (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> M (wa i) = None) ->
  image_bytes psegsAS a n = Some bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= a ->
  a + Z.of_nat n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> ro_cells psegsAS M a [CB n bs].
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI.
  intros M a n bs HP HI Hlo Hhi.
  pose proof (image_bytes_length psegsAS n a bs HI) as L.
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
  intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
  pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
  rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
Qed.



Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
  (forall i, AddrAS.seg2_lo <= i < AddrAS.seg2_hi -> M (wa i) = None) -> image_bytes psegsAS a n = Some bs ->
  AddrAS.seg2_lo <= a -> a + Z.of_nat n <= AddrAS.seg2_hi -> ro_cells psegsAS M a [CB n bs].
Proof. exact ro_CB_relro_namedA. Qed.



Abbreviation strlen_okA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_strlenA.strlen_okA.
Abbreviation strlen_keptA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_strlenA.strlen_keptA.
