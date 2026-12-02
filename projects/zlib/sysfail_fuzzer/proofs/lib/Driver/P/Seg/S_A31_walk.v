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

 
 
 
Definition S_U_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xeb8)).         
Definition S_U_RET_UNLINK : Z := (addr! (AddrPS.f_dsl_step + 0xebc)).    
Definition S_U_RET_NFDS : Z := (addr! (AddrPS.f_dsl_step + 0xec8)).      
Definition S_U_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0xee0)).      
Definition S_U_UNLINK : Z := AddrPS.f_tramp_sysm_unlink.
Definition S_U_NFDS : Z := AddrPS.f_tramp_sysm_nfds.
Definition S_U_NOTE : Z := AddrPS.f_dsl_note.
Definition S_FMT_UNL : Z := AddrPS.a_dsl_step_23.    
 
Definition skip31 (r : Z) : Z := if r =? 0 then 0 else 1.

Lemma S_U_ENTRY_arm : S_U_ENTRY = S_ARM_ENTRY 31.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma s31_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_U_RET_UNLINK) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_UNLINK) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_U_ENTRY, S_U_RET_UNLINK, S_U_UNLINK in *.
  zstep. exact K.
Qed.

 
 
 
Lemma s31_s1 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_U_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (skip31 r)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_NFDS) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_RET_UNLINK) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K. unfold S_U_RET_UNLINK, S_U_RET_NFDS, S_U_NFDS, skip31 in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; exact K.
Qed.

 
 
 
Lemma s31_s2 : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_U_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_UNL) x9 (Z_to_bv 64 n)
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_RET_NFDS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_U_RET_NFDS, S_U_RET_NOTE, S_U_NOTE, S_FMT_UNL in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s31_s3 : forall (Q : machine_state -> Prop) (b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  b = 0 \/ b = 1 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (2 * b)) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_U_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros B K. unfold S_DEPI, S_U_RET_NOTE in *.
  destruct B as [-> | ->]; cbn [Z.mul] in K; zstep; zstep; exact K.
Qed.
