(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition SU32_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1a7c)).     
Definition SU32_RET_PRES : Z := (addr! (AddrUS.f_dsl_step + 0x1a80)).
Definition SU32_RET_SIZE : Z := (addr! (AddrUS.f_dsl_step + 0x1a88)).
Definition SU32_RET_DIG : Z := (addr! (AddrUS.f_dsl_step + 0x1a90)).
Definition SU32_RET_NFDS : Z := (addr! (AddrUS.f_dsl_step + 0x1a98)).
Definition SU32_RET_C0 : Z := (addr! (AddrUS.f_dsl_step + 0x1aa4)).
Definition SU32_RET_C1 : Z := (addr! (AddrUS.f_dsl_step + 0x1ab0)).
Definition SU32_RET_C2 : Z := (addr! (AddrUS.f_dsl_step + 0x1abc)).
Definition SU32_RET_C3 : Z := (addr! (AddrUS.f_dsl_step + 0x1ac8)).
Definition SU32_RET_C4 : Z := (addr! (AddrUS.f_dsl_step + 0x1ad4)).
Definition SU32_RET_C5 : Z := (addr! (AddrUS.f_dsl_step + 0x1ae0)).
Definition SU32_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x22ac)).
Definition SU32_FMT : Z := AddrUS.a_dsl_step_44.    

Lemma SU32_ENTRY_arm : SU32_ENTRY = SU_ARM_ENTRY 32.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma su32_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_PRES) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_file_present) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_ENTRY, SU32_RET_PRES in *.
  zstep. exact K.
Qed.

 
 
 
Lemma su32_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_SIZE) x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_file_size) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_PRES) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_PRES, SU32_RET_SIZE in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma su32_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_DIG) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_SIZE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_SIZE, SU32_RET_DIG in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma su32_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_nfds) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_DIG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_DIG, SU32_RET_NFDS in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma su32_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C0) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_NFDS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_NFDS, SU32_RET_C0 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma su32_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C1) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C0) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_C0, SU32_RET_C1 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma su32_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C2) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_C1, SU32_RET_C2 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma su32_s7 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C3) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_C2, SU32_RET_C3 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma su32_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C4) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_C3, SU32_RET_C4 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma su32_s9 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_C5) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 5) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_calls) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C4) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU32_RET_C4, SU32_RET_C5 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma su32_s10 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u0 u1 u2 u3 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= sp -> sp + 32 < 2^64 ->
  rw_cells psegsUS m sp [C8 u0] -> rw_cells psegsUS m (sp + 8) [C8 u1] ->
  rw_cells psegsUS m (sp + 16) [C8 u2] -> rw_cells psegsUS m (sp + 24) [C8 u3] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' sp [C8 x23] -> rw_cells psegsUS m' (sp + 8) [C8 x24] ->
     rw_cells psegsUS m' (sp + 16) [C8 x25] -> rw_cells psegsUS m' (sp + 24) [C8 x10] ->
     munch [(sp, sp + 32)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU32_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU32_FMT)
                      x9 x18 x19 x20 x21 x22 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_C5) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SPL SPH C0 C1 C2 C3 MI K. unfold SU32_RET_C5, SU32_RET_NOTE, SU32_FMT in *.
  pose proof (munch_refl [(sp, sp + 32)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma su32_s11 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU32_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DEPI, SU32_RET_NOTE in *.
  zstep. zstep. zstep. exact K.
Qed.
