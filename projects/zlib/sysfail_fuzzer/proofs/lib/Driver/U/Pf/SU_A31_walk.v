(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SU31_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1180)).
Definition SU31_RET_UNLINK : Z := (addr! (AddrUS.f_dsl_step + 0x1184)).    
Definition SU31_RET_NFDS : Z := (addr! (AddrUS.f_dsl_step + 0x1190)).      
Definition SU31_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x11a8)).      
Definition SU31_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).          
Definition SU31_FMT : Z := AddrUS.a_dsl_step_31.    
 
Definition skip31U (r : Z) : Z := if r =? 0 then 0 else 1.

 
Lemma su31_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU31_RET_UNLINK) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_unlink) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU31_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU31_ENTRY, SU31_RET_UNLINK in *.
  zstep. exact K.
Qed.

 
Lemma su31_s1 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU31_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (skip31U r)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_nfds) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU31_RET_UNLINK) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros R K. unfold SU31_RET_UNLINK, SU31_RET_NFDS, skip31U in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; exact K.
Qed.

 
Lemma su31_s2 : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU31_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU31_FMT) x9 (Z_to_bv 64 n)
                    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU31_RET_NFDS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU31_RET_NFDS, SU31_RET_NOTE, SU31_FMT in *.
  do 6 zstep. exact K.
Qed.

 
Lemma su31_s3 : forall (Q : machine_state -> Prop) (b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  b = 0 \/ b = 1 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (2 * b)) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 b) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU31_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 b) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU31_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B K. unfold SU31_EXIT, SU31_RET_NOTE in *.
  destruct B as [-> | ->]; cbn [Z.mul] in K; zstep; zstep; exact K.
Qed.
