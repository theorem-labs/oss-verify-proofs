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

 
 
 
Definition S_E_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xbf8)).         
Definition S_E_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0xc00)).      
Definition S_E_RET_HDROP : Z := (addr! (AddrPS.f_dsl_step + 0xc14)).     
Definition S_E_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2264)).     
Definition S_E_FLAG : Z := AddrPS.f_dsl_flag.
Definition S_E_HDROP : Z := AddrPS.f_dsl_hdrop.
Definition S_E_NOTE : Z := AddrPS.f_dsl_note.
Definition S_FMT_END : Z := AddrPS.a_dsl_step_53.    
Definition S_STR_DEF : Z := AddrPS.a_dsl_step_20.    
Definition S_STR_INF : Z := AddrPS.a_dsl_step_52.    
 
Definition kind25 (w : Z) : Z := if w =? 0 then 4 else 3.
Definition str25S (w : Z) : Z := if w =? 0 then S_STR_INF else S_STR_DEF.

Lemma S_E_ENTRY_arm : S_E_ENTRY = S_ARM_ENTRY 25.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma s25_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_E_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_FLAG) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_E_ENTRY, S_E_RET_FLAG, S_E_FLAG in *.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s25_s1 : forall (Q : machine_state -> Prop) (w : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  w = 0 \/ w = 1 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_E_RET_HDROP) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (kind25 w)) x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_HDROP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 w) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_RET_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros W K. unfold S_E_RET_FLAG, S_E_RET_HDROP, S_E_HDROP, kind25 in *.
   
  destruct W as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; zstep; zstep; exact K.
Qed.

 
 
 
Lemma s25_s2 : forall (Q : machine_state -> Prop) (w r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  w = 0 \/ w = 1 -> r = 0 \/ r = 1 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_E_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 S_FMT_END)
                   (Z_to_bv 64 (str25S w)) (Z_to_bv 64 r) x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_RET_HDROP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros W RR K. unfold S_E_RET_HDROP, S_E_RET_NOTE, S_E_NOTE, S_FMT_END, str25S, S_STR_DEF, S_STR_INF in *.
  destruct W as [-> | ->]; cbn [Z.eqb] in K.
  -  
    zstep. zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  -  
    zstep. zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s25_s3 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = 1 ->
  (forall y10 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 2 else 0)) y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_E_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S_DEPI, S_E_RET_NOTE in *.
   
  destruct RR as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; eapply K.
Qed.
