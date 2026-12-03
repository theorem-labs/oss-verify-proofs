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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_G_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1500)).       
Definition S_G_BODY : Z := (addr! (AddrPS.f_dsl_step + 0x24f4)).        
Definition S_G_RET_FGET : Z := (addr! (AddrPS.f_dsl_step + 0x2508)).
Definition S_G_RET_PRES : Z := (addr! (AddrPS.f_dsl_step + 0x2510)).
Definition S_G_RET_SIZE : Z := (addr! (AddrPS.f_dsl_step + 0x2518)).
Definition S_G_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2530)).
Definition S_G_RET_REP : Z := (addr! (AddrPS.f_dsl_step + 0x254c)).
Definition S_G_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x255c)).
Definition S_FMT_FGET : Z := AddrPS.a_dsl_step_56.    
Definition S_REP_BYTES : Z := AddrPS.a_dsl_step_57.   

Lemma S_G_ENTRY_arm : S_G_ENTRY = S_ARM_ENTRY 30.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac rdbyteS30 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same30 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
 
 
Lemma s30_choice : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 (u8_val v P mod 2 + 1)) z10 z11 z12 x13 x14 x15
                           x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_G_BODY) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_G_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold S_G_ENTRY, S_G_BODY in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_f B1. try clear B1.
    zstep. zstep.
    replace (Z_to_bv 64 1) with (Z_to_bv 64 (u8_val v P mod 2 + 1))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    eapply K.
    - unfold u8_pc. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1). rewrite set_pc_same30. vat_close. exact V.
    - exact MI.
    - exact MU.
    - exact WM. }
  br_t B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS30 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep.
  replace (Z.land (zbyte_at P (mv_pc v)) 1) with (zbyte_at P (mv_pc v) mod 2)
    by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
  replace (zbyte_at P (mv_pc v) mod 2 + 1) with (u8_val v P mod 2 + 1)
    by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  eapply K.
  - unfold u8_pc. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1). unfold set_pc. vat_close. exact V.
  - exact MI.
  - exact MU.
  - exact WM.
Qed.

 
 
 
Lemma s30_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_FGET) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 AddrPS.d_sc_file) (Z_to_bv 64 16384)
                   x12 x13 x14 x15 x16 x17 (Z_to_bv 64 AddrPS.d_sc_file) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_get) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_BODY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_BODY, S_G_RET_FGET in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s30_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_PRES) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_present) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_FGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_RET_FGET, S_G_RET_PRES in *.
  zstep. zstep. exact K.
Qed.

Lemma s30_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_SIZE) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_size) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_PRES) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_RET_PRES, S_G_RET_SIZE in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s30_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_FGET) x20 x10 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_SIZE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_RET_SIZE, S_G_RET_NOTE, S_FMT_FGET in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s30_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_REP_BYTES) (Z_to_bv 64 0) x18 x19
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_RET_NOTE, S_G_RET_REP, S_REP_BYTES in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s30_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 x9 x8 x9 x19 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_keep_cap) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_REP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_G_RET_REP, S_G_RET_KEEP in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s30_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_G_RET_KEEP in *.
  zstep. zstep. zstep. exact K.
Qed.
