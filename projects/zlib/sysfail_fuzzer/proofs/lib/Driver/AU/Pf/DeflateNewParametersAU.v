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


Lemma prepare {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b1:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31:word) :
 0<=b1<256 ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b1)) (wz (117)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz (b1)) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2ff0))) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz (b1)) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2fe8))) fc None m (seg_rom psegsAUS)).
Proof. intros hb done. do 2 zstep. change 255 with (Z.ones 8);rewrite Z.land_ones by lia;rewrite Z.mod_small by lia;exact done. Qed.

Lemma parameters {rc:runConstT} (Q:machine_state->Prop) (R:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b0 b1 b2:Z)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x28 x29 x30 x31:word) :
 0<=b0<256 -> 0<=b1<256 -> 0<=b2<256 ->
 (forall w10 w11 w12 w13 w14:word, evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 w12 w13 w14 (wz (b0)) x16 x17 x18 x19 x20 (wz (b0 mod 12-2)) x22 x23 x24 (wz (b1 mod 11)) (wz (b2 mod 6)) (wz (b2)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3068))) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b1)) (wz (117)) x12 x13 x14 (wz (b0)) x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz (b1)) x26 (wz (b2)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2ff4))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hb0 hb1 hb2 done. do 15 zstep. do 14 zstep.
 assert (join:forall r0 r1 r2 w10 w11 w12 w13 w14, r0=wz (b0 mod 12-2) -> r1=wz (b1 mod 11) -> r2=wz (b2 mod 6) -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 w12 w13 w14 (wz (b0)) x16 x17 x18 x19 x20 r0 x22 x23 x24 r1 r2 (wz (b2)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3068))) fc None m (seg_rom psegsAUS))) by (intros ? ? ? ? ? ? ? ? -> -> ->;apply done).
 eapply join;clear join done;[byte_eq b0 hb0|byte_eq b1 hb1|byte_eq b2 hb2].
Qed.
