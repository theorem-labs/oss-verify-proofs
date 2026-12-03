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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_W_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x5f8)).         
Definition S_W_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x608)).      
Definition S_W_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x624)).     
Definition S_W_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x630)).      
Definition S_W_RET_GZW : Z := (addr! (AddrPS.f_dsl_step + 0x660)).       
Definition S_W_RET_GZE : Z := (addr! (AddrPS.f_dsl_step + 0x674)).       
Definition S_W_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x694)).      
Definition S_FMT_GZW : Z := AddrPS.a_dsl_step_13.    

Lemma S_W_ENTRY_arm : S_W_ENTRY = S_ARM_ENTRY 44.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma s44_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_W_ENTRY, S_W_RET_HGET in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s44_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 AddrPS.d_sc_io) (Z_to_bv 64 32768)
                   (Z_to_bv 64 1) x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_W_RET_HGET, S_W_RET_STAGE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s44_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_W_RET_STAGE, S_W_RET_FLAG in *.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s44_skip : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_W_RET_FLAG, S_DEPI in *.
  zstep. br_f B0. clear B0. zstep. exact K.
Qed.

 
 
 
Lemma s44_s3 : forall (Q : machine_state -> Prop) (h n sent : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < h < 2^64 -> 0 <= n < 2^31 -> sent = 0 \/ sent = 1 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_GZW) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 h) (Z_to_bv 64 AddrPS.d_sc_io)
                   (Z_to_bv 64 (if sent =? 0 then n else - 2^31)) x13 x14 x15 x16 x17
                   (Z_to_bv 64 h) (Z_to_bv 64 n) (Z_to_bv 64 sent) (Z_to_bv 64 (Z.lor sent n))
                   x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_gzwrite) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sent) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 h) (Z_to_bv 64 n) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros H N SN K. unfold S_W_RET_FLAG, S_W_RET_GZW in *.
  zstep. br_t B0. clear B0.
  zstep. zstep. zstep.
  destruct SN as [-> | ->].
  - zstep. br_t B1. clear B1. zstep. zstep. zstep. zstep. zstep.
    rewrite (swrap32_id (n + 0)) by lia. rewrite Z.add_0_r.
    change (if 0 =? 0 then n else - 2^31) with n in K. exact K.
  - zstep. br_f B1. clear B1. zstep. zstep. zstep. zstep. zstep. zstep.
    change (if 1 =? 0 then n else - 2^31) with (- 2^31) in K. exact K.
Qed.

 
 
 
Lemma s44_s4 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (w0 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= SP -> SP + 116 < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C4 w0] ->
  (forall m' : word -> option byte, mem_inv psegsS m' -> rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_GZE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x18 (Z_to_bv 64 (SP + 112))
                          x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_GZW) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S0 S1 MI CE K. unfold S_W_RET_GZW, S_W_RET_GZE in *.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma s44_s5 : forall (Q : machine_state -> Prop) (SP e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= SP -> SP + 116 < 2^64 -> -2^31 <= e < 2^31 ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_W_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZW) x19 x20 x9
                   (Z_to_bv 64 e) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_GZE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S0 S1 E CE K. unfold S_W_RET_GZE, S_W_RET_NOTE, S_FMT_GZW in *.
  zstep. rewrite (sx32_small e) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
 
 
Lemma s44_s6 : forall (Q : machine_state -> Prop) (r v5 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= r < 2^31 -> 0 <= v5 < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if (r =? 0) && negb (v5 =? 0) then 1 else 0))
                   (Z_to_bv 64 (if r =? 0 then 1 else 0)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 v5) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 v5) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_W_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R V K. unfold S_W_RET_NOTE, S_DEPI in *.
  zstep. zstep. zstep. zstep.
  assert (EQ1 : (r mod 18446744073709551616 <? 1) = (r =? 0)).
  { destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
    apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
  assert (EQ2 : Z.b2z (0 <? v5) = (if negb (v5 =? 0) then 1 else 0)).
  { destruct (Z.eqb_spec v5 0) as [->|NZ]; [reflexivity|].
    rewrite (proj2 (Z.ltb_lt 0 v5) ltac:(lia)). reflexivity. }
  rewrite EQ1, EQ2.
  destruct (r =? 0); destruct (v5 =? 0); cbn [andb negb Z.b2z Z.land] in *; exact K.
Qed.
