(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S34_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x5dc)).        
Definition S34_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x5f0)).     
Definition S34_RET_CLOSE : Z := (addr! (AddrUS.f_dsl_step + 0x620)).    
Definition S34_RET_FORGET : Z := (addr! (AddrUS.f_dsl_step + 0x28e4)).  
Definition S34_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2900)).    
Definition S34_FMT : Z := AddrUS.a_dsl_step_70.    
#[local] Abbreviation RERRNO := RMallocRep.RERRNO (only parsing).
#[local] Abbreviation RATP := RMallocRep.RATP (only parsing).

Lemma S34_ENTRY_arm : S34_ENTRY = SU_ARM_ENTRY 34.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su34_s0 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= sp -> sp + 352 < 2^64 ->
  rw_cells psegsUS m (sp + 128) [C8 u] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (sp + 128) [C8 (Z_to_bv 64 0)] -> munch [(sp + 128, sp + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S34_RET_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 6)
                      (Z_to_bv 64 (sp + 128)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SPL SPH C0 MI K. unfold S34_ENTRY, S34_RET_HGET in *.
  pose proof (munch_refl [(sp + 128, sp + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
Lemma su34_skip : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DEPI, S34_RET_HGET in *.
  zstep. br_t G0. clear G0. zstep. zstep. exact K.
Qed.



Lemma su34_s1 : forall (Q : machine_state -> Prop) (sp p fd : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (e0 hi : word)
    (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= sp -> sp + 352 < 2^64 -> 0 < p < 2^64 -> -2^31 <= fd < 2^31 ->
  rw_cells psegsUS m RERRNO [C4 e0] -> rw_cells psegsUS m (sp + 128) [C4 (Z_to_bv 64 fd); C4 hi] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 0)] -> munch [(RERRNO, RERRNO + 4)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S34_RET_CLOSE) (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 p)
                      (Z_to_bv 64 fd) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 RERRNO)
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_tramp_sysm_close) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SPL SPH PR FR CE CO MI K. unfold S34_RET_HGET, S34_RET_CLOSE in *.
  pose proof (munch_refl [(RERRNO, RERRNO + 4)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold RMallocRep.RERRNO, RMallocRep.RATP in *.
  zstep. br_f G0. clear G0.
  zstep. zstep. zstep. zstep. zstep.
  zstep. br_t G1. clear G1.
  zstep. zstep.
  zstep. br_t G2. clear G2.
  zstep. zstep.
  rewrite (sx32_small fd) by lia.
  zstep.
  eapply K; eassumption.
Qed.



Lemma su34_s2 : forall (Q : machine_state -> Prop) (vA p r e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 -> 0 <= e < 2^31 ->
  rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S34_RET_FORGET) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 p) (Z_to_bv 64 vA)
                   (Z_to_bv 64 6) (Z_to_bv 64 p) x13 x14 x15 x16 x17
                   (Z_to_bv 64 r) (Z_to_bv 64 (if r =? 0 then 0 else e)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_slot_forget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 p) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 RERRNO) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_RET_CLOSE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros R ER CE K. unfold S34_RET_CLOSE, S34_RET_FORGET in *.
  unfold RMallocRep.RERRNO in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K.
  - zstep. zstep. br_f G0. clear G0. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  - zstep. zstep. br_t G0. clear G0. zstep. rewrite (sx32_small e) by lia. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su34_s4 : forall (Q : machine_state -> Prop) (sp fd : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (hi : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= sp -> sp + 352 < 2^64 -> -2^31 <= fd < 2^31 ->
  rw_cells psegsUS m (sp + 128) [C4 (Z_to_bv 64 fd); C4 hi] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S34_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S34_FMT)
                   (Z_to_bv 64 fd) x18 x19 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_RET_FORGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SPL SPH FR CO K. unfold S34_RET_FORGET, S34_RET_NOTE, S34_FMT in *.
  zstep. rewrite (sx32_small fd) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su34_s5 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S34_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros R K. unfold S34_RET_NOTE, SU_DEPI in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; exact K.
Qed.
