(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_T_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1530)).     
Definition S_T_RET_PRES : Z := (addr! (AddrPS.f_dsl_step + 0x1534)).
Definition S_T_RET_SIZE : Z := (addr! (AddrPS.f_dsl_step + 0x153c)).
Definition S_T_RET_DIG : Z := (addr! (AddrPS.f_dsl_step + 0x1544)).
Definition S_T_RET_NFDS : Z := (addr! (AddrPS.f_dsl_step + 0x154c)).
Definition S_T_RET_C0 : Z := (addr! (AddrPS.f_dsl_step + 0x1558)).
Definition S_T_RET_C1 : Z := (addr! (AddrPS.f_dsl_step + 0x1564)).
Definition S_T_RET_C2 : Z := (addr! (AddrPS.f_dsl_step + 0x1570)).
Definition S_T_RET_C3 : Z := (addr! (AddrPS.f_dsl_step + 0x157c)).
Definition S_T_RET_C4 : Z := (addr! (AddrPS.f_dsl_step + 0x1588)).
Definition S_T_RET_C5 : Z := (addr! (AddrPS.f_dsl_step + 0x1594)).
Definition S_T_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1d20)).
Definition S_FMT_STAT : Z := AddrPS.a_dsl_step_30.    

Lemma S_T_ENTRY_arm : S_T_ENTRY = S_ARM_ENTRY 32.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma s32_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_PRES) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_present) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_ENTRY, S_T_RET_PRES in *.
  zstep. exact K.
Qed.

 
 
 
Lemma s32_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_SIZE) x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_size) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_PRES) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_PRES, S_T_RET_SIZE in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s32_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_DIG) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_SIZE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_SIZE, S_T_RET_DIG in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s32_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_nfds) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_DIG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_DIG, S_T_RET_NFDS in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s32_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C0) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_NFDS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_NFDS, S_T_RET_C0 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma s32_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C1) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_C0, S_T_RET_C1 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma s32_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C2) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_C1, S_T_RET_C2 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma s32_s7 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C3) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_C2, S_T_RET_C3 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma s32_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C4) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_C3, S_T_RET_C4 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma s32_s9 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_C5) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 5) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C4) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T_RET_C4, S_T_RET_C5 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s32_s10 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u0 u1 u2 u3 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 32 < 2^64 ->
  rw_cells psegsS m sp [C8 u0] -> rw_cells psegsS m (sp + 8) [C8 u1] ->
  rw_cells psegsS m (sp + 16) [C8 u2] -> rw_cells psegsS m (sp + 24) [C8 u3] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' sp [C8 x23] -> rw_cells psegsS m' (sp + 8) [C8 x24] ->
     rw_cells psegsS m' (sp + 16) [C8 x25] -> rw_cells psegsS m' (sp + 24) [C8 x10] ->
     munch [(sp, sp + 32)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_STAT)
                      x9 x18 x19 x20 x21 x22 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_C5) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH C0 C1 C2 C3 MI K. unfold S_T_RET_C5, S_T_RET_NOTE, S_FMT_STAT in *.
  pose proof (munch_refl [(sp, sp + 32)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma s32_s11 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_T_RET_NOTE in *.
  zstep. zstep. zstep. exact K.
Qed.
