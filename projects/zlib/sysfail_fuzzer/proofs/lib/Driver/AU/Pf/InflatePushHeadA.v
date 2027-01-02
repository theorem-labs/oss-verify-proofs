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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition entry : Z := (addr! (AddrAUS.f_dsl_step + 0x18ac)).
Definition want_return : Z := (addr! (AddrAUS.f_dsl_step + 0x18bc)).
Definition handle_found : Z := (addr! (AddrAUS.f_dsl_step + 0x18c8)).

Lemma arm_entry : entry = SAU_ARM_ENTRY 20.
Proof. vm_compute. reflexivity. Qed.

Section Caller.
  Context {rc : runConstT}.

  Lemma enter : forall (Q : machine_state -> Prop) (RNG : footprint) (R1 : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= R1 -> R1 + 224 <= 2^64 -> R1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (R1 + 112) [C8 w0] ->
    rng RNG (R1 + 112) 8 ->
    (forall m', munch [(R1 + 112, R1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (R1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz want_return) x2 x3 x4 x5 x6 x7 x8 (wz R1) x27 (wz (R1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_inf) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz R1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz entry) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros R0 RB R8 MI C RS K. unfold entry, want_return in *.
    pose proof (munch_refl [(R1 + 112, R1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 4 zstep.
    eapply K; eassumption.
  Qed.

  Lemma after_want : forall (Q : machine_state -> Prop) (R : footprint) (stream : Z) (m : mem)
      (fr : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= stream < 2 ^ 64 ->
    let returned := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz stream) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
    (stream = 0 -> evtF psegsAUS R Q (MS returned fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (stream <> 0 -> evtF psegsAUS R Q (MS returned fr (wz handle_found) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS R Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz stream) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          fr (wz want_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros bound. cbv zeta. intros missing found.
    unfold want_return, handle_found, SAU_DEPI in *. do 2 zstep.
    destruct (Z.eq_dec stream 0) as [->|nz].
    - brF_f H. zstep. exact (missing eq_refl).
    - brF_t H. exact (found nz).
  Qed.
End Caller.
