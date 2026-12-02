(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem CellBridge.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Inductive operation := CloseFD | SeekGzip | CloseGzip.
Definition code k : N := match k with CloseFD=>34 | SeekGzip=>50 | CloseGzip=>58 end.
Definition kind k : Z := match k with CloseFD=>6 | _=>5 end.
Definition entry k : Z := match k with
  | CloseFD => (addr! (AddrAUS.f_dsl_step+0x8f0)) | SeekGzip => (addr! (AddrAUS.f_dsl_step+0x36c)) | CloseGzip => (addr! (AddrAUS.f_dsl_step+0xcf8)) end.
Definition resume k : Z := match k with
  | CloseFD => (addr! (AddrAUS.f_dsl_step+0x904)) | SeekGzip => (addr! (AddrAUS.f_dsl_step+0x380)) | CloseGzip => (addr! (AddrAUS.f_dsl_step+0xd0c)) end.
Lemma address k : SAU_ARM_ENTRY (code k)=entry k.
Proof. destruct k;reflexivity. Qed.

Lemma walk {rc:runConstT} k (Q:machine_state->Prop) (RNG:footprint) (S1 vA:Z) (w:word) (m:mem)
    (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz vA -> 0<=S1 -> S1+224<=2^64 -> S1 mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1+112) [C8 w] -> rng RNG (S1+112) 8 ->
  (forall m', munch [(S1+112,S1+120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (S1+112) [C8 (wz 0)] ->
    evtF psegsAUS RNG Q (MS (mkR (wz (resume k)) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (kind k)) (wz (S1+112))
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
     FR (wz (entry k)) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> A0 A1 A8 MI C R K. pose proof (munch_refl [(S1+112,S1+120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  destruct k;cbn [resume entry kind] in *;do 5 zstep;rewrite ?Z.add_0_r;eapply K;eassumption.
Qed.
