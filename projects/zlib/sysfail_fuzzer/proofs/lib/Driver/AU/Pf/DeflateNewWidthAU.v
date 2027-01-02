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


Ltac byte_eq b Hb :=
  apply bv_eq;
  lazymatch goal with
  | |- ?L = ?R =>
      let f0 := eval pattern b in (Z.eqb L R) in
      lazymatch f0 with
      | ?f _ =>
          let E := fresh "EB" in
          pose proof (byte_cases f ltac:(vm_compute; reflexivity) b Hb) as E;
          cbv beta in E; apply Z.eqb_eq in E; exact E
      end
  end.


Lemma base_width {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=b<256 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (b mod 8+8)) (wz (b mod 8)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1588))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1580))) fc None m (seg_rom psegsAUS)).
Proof. intros hb done. do 2 zstep. change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact done. Qed.

Lemma wrap_mode {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31:word) :
 0<=b<256 ->
 (forall w11 w12:word, evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b mod 3)) w11 w12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz (171)) x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x15b0))) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz (171)) x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x1594))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hb done. do 7 zstep. assert (join:forall u11 u12 r, r=wz (b mod 3) -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r u11 u12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz (171)) x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x15b0))) fc None m (seg_rom psegsAUS))) by (intros u11 u12 ? ->;apply done). eapply join. byte_eq b hb.
Qed.

Lemma select_width {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b w:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=b<8 -> 0<=w<3 ->
 (forall w11:word, evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (w)) w11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (DeflateNewModel.width b w)) (wz (b)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fc8))) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (w)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (b+8)) (wz (b)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x15b0))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hb hw done. assert (w=0 \/ w=1 \/ w=2) as cases by lia;destruct cases as [E|[E|E]];subst w;unfold DeflateNewModel.width in done;cbn [Z.eqb Pos.eqb] in done.
 - zstep. brF_f b0. zstep. apply done.
 - zstep. brF_t b0. zstep. zstep. brF_t b1. do 2 zstep.
   replace (0 + - (b+8)) with (-8-b) by lia. apply done.
 - zstep. brF_t b0. zstep. zstep. brF_f b1. do 2 zstep. apply done.
Qed.
