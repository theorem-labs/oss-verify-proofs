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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_F_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x19f8)).       
Definition S_F_TAKE : Z := (addr! (AddrPS.f_dsl_step + 0x1a30)).
Definition S_F_RET_TAKE : Z := (addr! (AddrPS.f_dsl_step + 0x1a40)).
Definition S_F_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0x1a48)).
Definition S_F_RET_SET : Z := (addr! (AddrPS.f_dsl_step + 0x1a50)).
Definition S_F_RET_DIG : Z := (addr! (AddrPS.f_dsl_step + 0x1a5c)).
Definition S_F_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1a78)).
Definition S_F_FILL : Z := (addr! (AddrPS.f_dsl_step + 0x2ecc)).
Definition S_F_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x2ed4)).
Definition S_F_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x2ef8)).
Definition S_F_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x2f30)).
Definition S_F_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x2f4c)).
Definition S_FMT_FSET : Z := AddrPS.a_dsl_step_39.    
 
Definition S_F_TARGET (r : Z) : Z := if r =? 1 then S_F_FILL else if r =? 0 then S_F_TAKE else S_F_HGET.

Lemma S_F_ENTRY_arm : S_F_ENTRY = S_ARM_ENTRY 29.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac rdbyteS29 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same29 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
 
 
 
Lemma s29_choice_end : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8_pre vA v P -> mv_frame_end v <= mv_pc v ->
  (forall z10 z11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 x12 x13 x14 x15
                           x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_F_TAKE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_F_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PRE GE1 K. unfold S_F_ENTRY, S_F_TAKE in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
   
  zstep. zstep. zstep. br_t B1. try clear B1.
  eapply K.
Qed.

 
Lemma s29_choice_byte : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P -> mv_pc v < mv_frame_end v ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) z10 z11 z12 x13 x14 x15
                           x16 x17 x18 (Z_to_bv 64 (u8_val v P mod 4)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (S_F_TARGET (u8_val v P mod 4))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_F_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE LT1 K. unfold S_F_ENTRY in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS29 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep.
  replace (Z.land (zbyte_at P (mv_pc v)) 3) with (zbyte_at P (mv_pc v) mod 4)
    by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
  assert (UV : u8_val v P = zbyte_at P (mv_pc v))
    by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  rewrite <- UV in *.
  pose proof (Z.mod_pos_bound (u8_val v P) 4 ltac:(lia)) as RB.
  set (r := u8_val v P mod 4) in *.
  destruct (Z.eq_dec r 1) as [R1E|R1N].
  -  
    br_f B2. try clear B2. zstep.
    unfold S_F_TARGET in K. rewrite R1E in K. cbn in K. unfold S_F_FILL in K.
    rewrite R1E. eapply K; [rewrite UP; unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
  - br_t B2. try clear B2.
     
    zstep.
    destruct (Z.eq_dec r 0) as [R0E|R0N].
    + br_t B3. try clear B3.
      unfold S_F_TARGET in K. rewrite R0E in K. cbn in K. unfold S_F_TAKE in K.
      rewrite R0E. eapply K; [rewrite UP; unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
    + br_f B3. try clear B3. zstep.
      unfold S_F_TARGET in K. rewrite (proj2 (Z.eqb_neq r 1) R1N), (proj2 (Z.eqb_neq r 0) R0N) in K. unfold S_F_HGET in K.
      eapply K; [rewrite UP; unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
Qed.

 
 
 
Lemma s29_take0 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_TAKE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 65536)
                   (Z_to_bv 64 (sp + 112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_take) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_TAKE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH K. unfold S_F_TAKE, S_F_RET_TAKE in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

Lemma s29_take1 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (w : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> rw_cells psegsS m (sp + 112) [C8 w] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   w x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_JOIN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_TAKE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH CW K. unfold S_F_RET_TAKE, S_F_JOIN in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s29_join : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_SET) x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_set) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_F_JOIN, S_F_RET_SET in *.
  zstep. zstep. exact K.
Qed.

Lemma s29_set_nz : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (r : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 -> r <> 0 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_SET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR RNZ K. unfold S_F_RET_SET, S_DEPI in *.
  zstep. br_f B. try clear B. zstep. zstep. zstep. exact K.
Qed.

Lemma s29_set_z : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_DIG) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_SET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_F_RET_SET, S_F_RET_DIG in *.
  zstep. br_t B. try clear B. zstep. exact K.
Qed.

Lemma s29_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_FSET) x9 x18 x10 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_DIG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_F_RET_DIG, S_F_RET_NOTE, S_FMT_FSET in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

Lemma s29_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_F_RET_NOTE in *.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s29_fill0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_FILL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_F_FILL, S_F_RET_U16 in *.
  zstep. zstep. exact K.
Qed.

Lemma s29_fill_zero : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 AddrPS.d_sc_file) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_JOIN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_F_RET_U16, S_F_JOIN in *.
  zstep. br_t B. try clear B. zstep. zstep. zstep. zstep. exact K.
Qed.

Lemma s29_fill_pre : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (u : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < u < 65536 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 AddrPS.d_sc_file) (Z_to_bv 64 1332534557)
                   (Z_to_bv 64 (AddrPS.d_sc_file + u)) (Z_to_bv 64 AddrPS.d_sc_file) x14 x15 x16 x17
                   (Z_to_bv 64 u) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_LOOP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR K. unfold S_F_RET_U16, S_F_LOOP in *.
  zstep. br_f B. try clear B.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.land u 4294967295) with u
    by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  exact K.
Qed.



Lemma s29_fill_loop : forall (k : nat) (Q : machine_state -> Prop) (vA D j n : Z) (bs : list byte) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < vA -> vA + VSIZE <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m D [CB (length bs) bs] -> 0 < D -> Z.of_nat (length bs) = n -> D + n < 2^64 ->
  (D + n <= vA \/ vA + VSIZE <= D) ->
  0 <= j < n -> Z.of_nat k = n - j ->
  (forall (m' : word -> option byte) (y14 y15 : word),
     let '(bs', x') := P_stage.fillw k j (mv_rng v) bs in
     VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' D [CB (length bs) bs'] ->
     munch [(D, D + n); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 (Z_to_bv 64 1332534557) (Z_to_bv 64 (D + n))
                      (Z_to_bv 64 (D + n)) y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S_F_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 (Z_to_bv 64 1332534557) (Z_to_bv 64 (D + n))
                   (Z_to_bv 64 (D + j)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_F_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros until x31; intros VP VB V WF MI BS D0 LN DHI SEP JR KE K; [lia|].
  unfold S_F_LOOP, S_F_JOIN in *. unfold VSIZE in *.
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
  pose proof (munch_refl [(D, D + n); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct SEP as [SEP|SEP].
  all: vat_open V.
   
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite P_stage.xs_eq.
  all: pose proof (KitFacts.xorshift_next_range (mv_rng v) RR) as XR; set (x' := DslState.xorshift_next (mv_rng v)) in *.
   
  all: zstep; zstep; zstep.
  all: change (Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24) with (P_stage.mbyte x').
  all: assert (MBR : 0 <= P_stage.mbyte x' < 2^64)
         by (unfold P_stage.mbyte; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
             rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia));
             split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
   
  all: pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
  all: pose proof (u8arr_store_ok psegsS _ _ _ j (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
  all: zstep; rewrite ?P_stage.le1_lit by lia.
  all: pose proof (u8arr_write psegsS _ _ _ j (Z_to_bv 8 (P_stage.mbyte x')) DA ltac:(lia)) as DA2; clear DA BS; store_done.
  all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS; rewrite upd_length in BS; clear DA2.
   
  all: zstep; zstep.
  all: destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
  1,3: br_f Br; clear Br; zstep; assert (k = 0%nat) by lia; subst k; cbn [P_stage.fillw] in K;
       replace (D + j + 1) with (D + n) by lia;
       eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
  all: br_t Br; clear Br; replace (D + j + 1) with (D + (j + 1)) by lia.
  all: eapply (IH Q vA D (j + 1) n (upd bs (Z.to_nat j) (Z_to_bv 8 (P_stage.mbyte x'))) (set_rng v x'));
         try first [exact MI| lia].
  all: try (unfold set_rng; vat_close; exact V).
  all: try (destruct WF; split; cbn; try assumption; unfold zu64; lia).
  all: try (rewrite upd_length; first [exact BS| lia]).
  all: intros m' y14 y15; cbn [P_stage.fillw] in K; fold x' in K; specialize (K m' y14 y15); cbn [mv_rng set_rng].
  all: destruct (P_stage.fillw k (j + 1) x' (upd bs (Z.to_nat j) (Z_to_bv 8 (P_stage.mbyte x')))) as [bs' x''] eqn:EF.
  all: rewrite upd_length; intros V' BS' MU' WM' MI'; eapply K; [| exact BS'| | | exact MI'].
  all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
  all: try (eapply munch_trans; [exact MU| exact MU']).
  all: try (eapply wmono_trans; [exact WM| exact WM']).
Qed.

 
 
 
Lemma s29_hget0 : forall (Q : machine_state -> Prop) (sp r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> (r = 2 \/ r = 3) ->
  rw_cells psegsS m (sp + 64) [C8 u] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 64) [C8 (Z_to_bv 64 0)] -> munch [(sp + 64, sp + 72)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_F_RET_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8
                      (Z_to_bv 64 (if r =? 2 then 1 else 2)) (Z_to_bv 64 (sp + 64)) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r)
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH RR C0 MI K. unfold S_F_HGET, S_F_RET_HGET in *.
  pose proof (munch_refl [(sp + 64, sp + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct RR as [-> | ->].
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  all: eapply K; eassumption.
Qed.

Lemma s29_hget_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_F_RET_HGET in *.
  zstep. br_f G0. try clear G0. zstep. zstep. zstep. exact K.
Qed.

Lemma s29_hget_ok : forall (Q : machine_state -> Prop) (sp p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (w : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> 0 < p < 2^64 -> rw_cells psegsS m (sp + 64) [C8 w] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x19 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                   w x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_JOIN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_F_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH PR CW K. unfold S_F_RET_HGET, S_F_JOIN in *.
  zstep. br_t G0. try clear G0. zstep. zstep. zstep. exact K.
Qed.
