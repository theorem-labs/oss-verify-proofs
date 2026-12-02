(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition entry : Z := addr! (AddrAUS.f_dsl_step+0x1ddc).
Definition returned : Z := addr! (AddrAUS.f_dsl_step+0x1dec).
Lemma at_opcode : entry=SAU_ARM_ENTRY 10.
Proof. vm_compute;reflexivity. Qed.
Section Steps.
Context {rc:runConstT}.
Variables (Q:machine_state->Prop)(R:footprint)(m:mem)(fr:bvmap 5 word)(fc:bv 32).
Lemma start s1 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) w :
  0<=s1 -> s1+224<=2^47 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (s1+112) [C8 w] -> ExecF.rng R (s1+112) 8 ->
  (forall mx,munch [(s1+112,s1+120)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    rw_cells psegsAUS mx (s1+112) [C8(wz 0)] ->
    evtFA psegsAUS R Q (MS (mkR (wz returned) x2 x3 x4 x5 x6 x7 x8 (wz s1)
       x27 (wz (s1+112)) x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_want_def) fc None mx (seg_rom psegsAUS))) ->
  evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
       x10 x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros lo hi mi old range next. unfold entry,returned in *.
  pose proof (munch_refl [(s1+112,s1+120)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
  do 4 zstep. eapply next;eassumption.
Qed.
End Steps.
